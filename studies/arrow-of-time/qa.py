import fitz,sys
from PIL import Image
name=sys.argv[1]
d=fitz.open(name+'.pdf')
for p in d:
 b=[b for b in p.get_text('blocks') if 50<b[1]<735];print(p.number+1,round(max((k[3] for k in b),default=0)),str(b[0][4])[:42].strip().replace('\n',' ') if b else 'no body')
 if not p.number%6:sheet=Image.new('RGB',(3*333,2*432),'#ccc')
 pix=p.get_pixmap(matrix=fitz.Matrix(.54,.54),alpha=False)
 sheet.paste(Image.frombytes("RGB",(pix.width,pix.height),pix.samples),((p.number%3)*333,((p.number%6)//3)*432))
 if p.number%6==5 or p.number+1==len(d):sheet.save(name+str(p.number//6)+'.png')
