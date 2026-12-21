"""Build the combined PDF from the seven PDF inputs using PyMuPDF."""
from pathlib import Path
import fitz
parts = [
 ("Reader's guide", "Dossier_Guide"),
 ("I. Point and Selmer stability", "Nonabelian_Stability"),
 ("II. Passing to quotients", "Class_Two_Stability"),
 ("III. Varying the Heisenberg quotient", "Heisenberg_Discriminant"),
 ("IV. Counting the full class", "Class_Two_Count"),
 ("V. The Heisenberg count", "Heisenberg_Count"),
 ("VI. The original fixed-quotient argument", "Heisenberg_Fiber")
]
out = fitz.open()
outline=[]
starts=[]
for name,filename in parts:
    path=Path(filename+'.pdf')
    src=fitz.open(path)
    offset=len(out)
    outline.append([1,name,offset+1])
    starts.append(offset)
    out.insert_pdf(src)
    for level,title,page in src.get_toc():
        if page>0: outline.append([1+level,title,offset+page])
    for pg in src:
        for a in pg.get_links():
            if a["kind"]==fitz.LINK_NAMED and a.get("page",-1)>=0:
                z=src[a["page"]].rect.height - a["to"].y
                out[offset+pg.number].insert_link({"kind":fitz.LINK_GOTO,"from":a["from"],
                    "page":offset+a["page"],"to":fitz.Point(0,max(z-20,0))})
    src.close()
print("Section starts", [x+1 for x in starts])
out.set_toc(outline, collapse=1)
out.set_metadata({"title":"Nonabelian extensions and elliptic curves | Research dossier", "subject":"Point stability, Selmer coranks and field counts, 20 December 2026", "author":"OpenAI Codex | Research draft"})
p=out[1]
targets=[s.split(". ",1)[1] for s,_ in parts[1:]]
for idx,txt in enumerate(targets):
    boxes=p.search_for(txt)
    assert len(boxes)==1,(txt,boxes)
    r=boxes[0]
    p.insert_link({"kind":fitz.LINK_GOTO, "from":fitz.Rect(72,r.y0-2,r.x1+2,r.y1+2),"page":starts[1+idx],"to":fitz.Point(0,0)})
out.save("Nonabelian_Dossier.pdf",garbage=4,deflate=True)
out.close()
with fitz.open("Nonabelian_Dossier.pdf") as check:
    assert [link["page"] for link in check[1].get_links() if link["kind"]==fitz.LINK_GOTO] == starts[1:]
    assert all(len(p.get_text())>160 for p in check)
    assert all("??" not in p.get_text() for p in check)
    assert all(0<=link["page"]<len(check) for p in check for link in p.get_links() if link["kind"]==fitz.LINK_GOTO)
    print(len(check),"pages,",len(check.get_toc()),"outline entries,",sum(len(p.get_links()) for p in check),"links")

