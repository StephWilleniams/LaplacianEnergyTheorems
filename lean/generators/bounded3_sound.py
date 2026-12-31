# writes BdsSound.lean (n = 3) from BdSound.lean in the current directory: python3 generators/bounded3_sound.py
s=open('BdSound.lean').read()
def r(a,b,cnt=None):
    global s
    assert a in s,a
    if cnt: assert s.count(a)==cnt,(a,s.count(a))
    s=s.replace(a,b)
r("Soundness of the checker in BdEdge.lean","Soundness of the checker in BdsEdge.lean")
r("import Sound2\nimport BdEdge","import BdSound\nimport BdsEdge")
r("namespace Bdg\nopen Edge2 (InI param natS)","namespace Bds\nopen Edge2 (InI param natS)\nopen Bdg (Cell Sd side Tree lo hi cz split_box lo_ok hi_ok)")
i=s.index("def cz (p : Bool)");j=s.index("lemma deg_closed");s=s[:i]+s[j:]
i=s.index("lemma side_hom");j=s.index("lemma Fall_hom");s=s[:i]+s[j:]
i=s.index("lemma split_box");j=s.index("/-- **An accepted tree");s=s[:i]+s[j:]
r("Cu Cv n Q d d'","Cu Cv ks n Q d d'")
r("(n Q d d' : ℤ)","(ks : Ks) (n Q d d' : ℤ)")
r("{n Q d d' : ℤ}","{ks : Ks} {n Q d d' : ℤ}")
r("(cz k) (cz k') 0 0 0 0","(cz k) (cz k') ⟨0, 0, 0, 0⟩ 0 0 0 0")
r("(cz Cu.pos) (cz Cv.pos) 0 0 0 0","(cz Cu.pos) (cz Cv.pos) ⟨0, 0, 0, 0⟩ 0 0 0 0")
r("simp only [Bool.cond_true, Bool.cond_false, F, rops]","simp only [Bool.cond_true, Bool.cond_false, F3, Bdg.F, rops]")
r("Hu ^ 2 * Ju ^ 2 * Hv ^ 2 * Jv ^ 2 * I ^ 2 * F1","Hu ^ 4 * Ju ^ 3 * Hv ^ 4 * Jv ^ 3 * I ^ 3 * F1")
r(":= side_hom",":= Bdg.side_hom")
r("unfold F1 Fall F\n","unfold F1 Fall F3 Bdg.F\n")
r("mask W 243","mask W 1600")
r("  simp only [rops]\n  ring\n","  simp only [rops]\n  push_cast\n  ring\n")
r("end Bdg\n#print axioms Bdg.chk_sound","end Bds\n#print axioms Bds.chk_sound")
open('BdsSound.lean','w').write(s)
