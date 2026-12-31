# chk11: independent exact check of the certificates of PROOF_Y2.md (2026-12-30)
## Verdicts
| certificate | result | roots / leaves / tests / depth | min Bernstein coefficient |
|---|---|---|---|
| n8.txt + n8.tree (a=8/11, 16/11) | ACCEPT, all y in (0,1/8] | 186 / 1129 / 4178 / 19 | 1.084e-4 |
| n7.txt + n7.tree (a=14/19, 28/19) | ACCEPT, all y in (0,1/7] | 642 / 7658 / 29858 / 24 | 1.01e-6 |

Lemma K2 at y=0: 72 and 92 boxes. chkz.py and gz.cpp were not opened before both verdicts; chkz.py was read afterwards, gz.cpp never.
sha256: PROOF_Y2.md 44e338b1a578719f75c109765465fec44861b58726775340d393fed2ea042893
 n8.txt 4b9b1d5f7218d8fb20cfab99fdb6422082c137ee45b91ac53cf8c0ce46691af3 ; n8.tree f99f1966f2d0299764eae143935268fcd2a888b494f57a61e4b075b8addb4c9d
 n7.txt dc05b148616d69e7f85370522f8073d46574ba05da36da773be99acb959184ed ; n7.tree 0a7dab8d9cae45f548b42448791cc81f253ec87165efa1e08f6644bf927d75a2
 chk11.cpp 0497e219a475fb11bf17a809e8c59cc44dddc76af430094f0ccd99b56b54da2a
There was no PROOF_Y2_n7.md at the time; n7 was checked against the general text of PROOF_Y2.md.
## Method
C++ (clang _BitInt, every operation guarded by a bit-length test). F is expanded symbolically from the definitions as a polynomial in (pu,mu,pv,mv,t,y);
its true degrees are compared with the declared ones; each leaf uses an exact monomial-to-Bernstein change of basis at the declared degrees.
(chkz.py instead interpolates from values at nodes.) Run: `./chk11 mult.txt tree [progressfile]`; with a progress file it can be restarted.
## Tests
* direct.py: 3000 random rational points per certificate, F from the definitions with division by real d: 0 mismatches; Bernstein form at 120 of them: 0 mismatches.
* mutate.py: n8 25/25 damaged certificates rejected; n7 24/25. The accepted one (z_v doubled at tree line 16) is still a valid certificate: that leaf also passes with z_v = 0, and chkz.py's coefficients for it are >= 34 in all three cases.
* sample.py (floating point): 200000 random admissible states per certificate with REAL degrees inside the classes and z from the tree: min E' = .0159 (n8, 110 of 186 roots hit), .0099 (n7, 476 of 642).
## Re-derivation: no gap found in 5, 5.1, 5.2, 6.1, 6.2, 7.1-7.4
(2.1)-(2.3), (K), (Y2+), (S3), (5.1) were also re-derived as far as needed for E'.
## Findings about the text
1. 7.1 "1/cmin <= 1/c0" does not give the whole range. Theorem S needs cmin = c0 and cmax = 0 (or several certificates that together cover (0,1/c0]). Both files satisfy it. chkz.py has the same condition and would print EXACT OK, with the range, for a partial certificate.
2. 7.4 "between 432 and 8000 numbers": the minimum is 1296.
3. 7.4 divides by E_u E_v too, but only D_u, D_v > 0 is justified. Add: E_u = y(c+p_u) >= y d_u > 0 at a full end.
4. Not stated: knots strictly increasing; class intervals and strips non-empty; strips in file order; cells of class 0 first (so that the leaf multipliers Y_8, Y_9 belong to u).
5. 6.1 needs a' < 1; 7.1 does not list it. It follows: a NM <= c0 Bm and NM >= c0/(c0-1) give K <= a/(c0(c0-1)) < a/(c0-1) <= Bm, so a+K < a+Bm <= 1.
6. The cell table, "186 roots", "1/77" and 7.5 are specific to n8; 28/19 needs its own table and numbers.
Otherwise the text was sufficient: nothing had to be inferred from the certificate files.
## Not checked
Sections 2 and 3 beyond what section 5 uses (refereed elsewhere), section 8's tests, gz.cpp, compiler correctness; nothing formalised.
