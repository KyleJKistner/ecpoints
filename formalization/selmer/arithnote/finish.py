"""Add running heads, page navigation, and print folios to the typeset text.
Run this file from the same directory after pdflatex.
Output in the parent folder keeps the original typeset pages available.
"""
import fitz
from io import BytesIO
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

headings = [
 "Arithmetic identification", "The full complex and finite records", "Corrected Frobenius values",
 "Local exactness and scalar trace", "Constructing the paired presentation", "The constant lift",
 "The local sign", "Auxiliary scalar traces", "Transport of the matrix", "Verification and remaining obligations"
]
src=fitz.open('Arithmetic_Identification.pdf')
assert len(src) == len(headings)
out=fitz.open()
for i,p in enumerate(src):
    width,height = p.rect.width,p.rect.height
    temp = BytesIO()
    f=canvas.Canvas(temp,pagesize=(width,height),invariant=1)
    teal=HexColor("#006859")
    grey=HexColor("#526674")
    light=HexColor("#B7C6C7")
    l,r=75.6,width-75.6
    f.setFillColor(teal)
    f.setFont('Helvetica-Bold',9)
    f.drawString(l,height-46,"SELMER GROUPS    /    FORMAL VERIFICATION")
    f.setFillColor(grey)
    f.setFont('Helvetica',9)
    f.drawRightString(r,height-46,"20 DECEMBER 2026")
    f.setLineWidth(.5)
    f.setStrokeColor(light)
    f.line(l,height-54,r,height-54)
    f.setFont('Helvetica',9)
    f.drawString(l,43,"Research supplement     /     Lean 4.19.0")
    f.setFont('Helvetica-Bold',9)
    f.setFillColor(teal)
    f.drawRightString(r,43,f"{i+1}   /   {len(src)}")
    f.showPage()
    f.save()
    layer=fitz.open(stream=temp.getvalue(),filetype="pdf")
    out.insert_pdf(src,from_page=i,to_page=i)
    out[-1].show_pdf_page(p.rect,layer,0)
    layer.close()
out.set_metadata({"title":"Arithmetic identification of the paired Selmer matrix",
                  "subject":"Cochain construction and an exact Frobenius coefficient"})
out.set_toc([[1,title,i+1] for i,title in enumerate(headings)])
out.save('../Arithmetic_Identification.pdf',garbage=4,deflate=True)

