"""Fresh source-only rebuild of every prerequisite and the conditional gap theorem."""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,tempfile
HERE=Path(__file__).resolve().parent
REV='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MODULES=[('SmallPrimes',44),('GapFactors',24),('FiniteNumber',13),
 ('NumberProfile',2),('CenterFloor',3),('GapResidue',1),('AllGaps',2)]
def call(args,**kw):
    p=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,**kw)
    if p.returncode:raise RuntimeError(p.stdout)
    return p.stdout
def main():
    assert __debug__
    parser=argparse.ArgumentParser()
    parser.add_argument('--project',required=True,type=Path,help='prepared pinned formal-conjectures checkout')
    parser.add_argument('--log',type=Path,help='optional path for fresh clean build log')
    args=parser.parse_args();project=args.project.resolve()
    assert call(['git','rev-parse','HEAD'],cwd=project).strip()==REV
    manifest=json.loads((HERE/'source_manifest.json').read_text())
    assert manifest['formal_conjectures']==REV
    assert set(manifest['files'])=={'proof/'+name+'.lean' for name,count in MODULES}
    for name,entry in manifest['files'].items():
        assert hashlib.sha256((HERE/name).read_bytes()).hexdigest()==entry['sha256'],name
    lp=call(['lake','env','printenv','LEAN_PATH'],cwd=project).strip()
    reports=[];lines=['formal-conjectures '+REV,'Seven modules rebuilt freshly from the bundled sources; no project-specific proof binaries reused.']
    with tempfile.TemporaryDirectory(prefix='a056777-gap50-') as tmp:
        work=Path(tmp);env=dict(os.environ,LEAN_PATH=str(work)+os.pathsep+lp)
        for name,count in MODULES:
            src=HERE/'proof'/(name+'.lean');raw=src.read_bytes();(work/src.name).write_bytes(raw)
            out=call(['lean','+leanprover/lean4:v4.33.1','-j','1','-o',name+'.olean',src.name],cwd=work,env=env)
            assert not any(w in out for w in ['error:','warning:','sorryAx','ofReduceBool','trustCompiler'])
            found=re.findall(r"'([^'\n]+)' depends on axioms: \[([^]]*)\]",out)
            assert len(found)==count,(name,len(found))
            assert all(set(a.replace(' ','').split(','))<={'propext','Classical.choice','Quot.sound'}for n,a in found)
            reports.extend(found);lines+=['Check '+src.name+' '+hashlib.sha256(raw).hexdigest(),out.rstrip()]
            print(name+': '+str(count)+' clean reports',flush=True)
    assert len(reports)==len({n for n,a in reports})==89
    assert reports[-1][0]=='NegativeGapAllM.actual_number_profile'
    if args.log:args.log.write_text('\n'.join(lines)+'\n')
    print('All89 distinct reports pass;3 latest exports and86 earlier prerequisites were rebuilt from source.')
    print('Scope: conditional number/transfer/sharp-profile gap A>=50, not either complete original A056777 declaration.')
if __name__=='__main__':main()
