/-
LE(G) ≥ (8/5) τ(G) for small mean degree, by an elementary induction with a penalty for lost edges. Every file `Elem.S<lo>__<hi>` contains an accepted
certificate for the mean degrees in the slice [lo, hi]; `El.lapEnergy_of_good` (ElInd.lean) turns it into the inequality. Mean degree ≤ 4.77: Bounded.lean.
Written by generators/elem_final.py.
-/
import ElInd
import Bounded
import Elem.S4_76__4_96
import Elem.S4_96__4_98
import Elem.S4_98__5
import Elem.S5__5_01
import Elem.S5_01__5_21
import Elem.S5_21__5_41
import Elem.S5_41__5_61
import Elem.S5_61__5_81
import Elem.S5_81__5_87
import Elem.S5_87__5_89
import Elem.S5_89__5_9
import Elem.S6_04__6_14
import Elem.S6_14__6_34
import Elem.S6_34__6_54
import Elem.S6_54__6_74
import Elem.S6_74__6_78
import Elem.S6_78__6_8
import Elem.S6_8__6_805
import Elem.S6_805__6_82
import Elem.S7_07__7_13
import Elem.S7_13__7_23
import Elem.S7_23__7_43
import Elem.S7_43__7_63
import Elem.S7_63__7_69
import Elem.S7_69__7_73
import Elem.S7_73__7_735
import Elem.S7_735__7_74
import Elem.S7_74__7_75
import Elem.S7_75__7_76
import Elem.S7_76__7_77
import Elem.S8_09__8_11
import Elem.S8_11__8_15
import Elem.S8_15__8_21
import Elem.S8_21__8_31
import Elem.S8_31__8_51
import Elem.S8_51__8_61
import Elem.S8_61__8_67
import Elem.S8_67__8_69
import Elem.S8_69__8_695
import Elem.S8_695__8_715
import Elem.S8_715__8_735
import Elem.S8_735__8_74
import Elem.S9_1__9_12
import Elem.S9_12__9_13
import Elem.S9_13__9_15
import Elem.S9_15__9_19
import Elem.S9_19__9_25
import Elem.S9_25__9_31
import Elem.S9_31__9_35
import Elem.S9_35__9_36
import Elem.S9_36__9_365
import Elem.S9_365__9_385
import Elem.S9_385__9_395
import Elem.S9_395__9_415
import Elem.S9_415__9_455
import Elem.S9_455__9_515
import Elem.S9_515__9_615
import Elem.S9_615__9_655
import Elem.S9_655__9_665
import Elem.S9_665__9_675
import Elem.S9_675__9_68
import Elem.S9_68__9_7
import Elem.S9_7__9_71
import Elem.S10_11__10_13
import Elem.S10_13__10_14
import Elem.S10_14__10_16
import Elem.S10_16__10_2
import Elem.S10_2__10_26
import Elem.S10_26__10_28
import Elem.S10_28__10_29
import Elem.S10_29__10_295
import Elem.S10_295__10_3
import Elem.S10_3__10_32
import Elem.S10_32__10_34
import Elem.S10_34__10_36
import Elem.S10_36__10_38
import Elem.S10_38__10_4
import Elem.S10_4__10_42
import Elem.S10_42__10_44
import Elem.S10_44__10_46
import Elem.S10_46__10_47
import Elem.S10_47__10_49
import Elem.S10_49__10_53
import Elem.S10_53__10_59
import Elem.S10_59__10_63
import Elem.S10_63__10_64
import Elem.S10_64__10_645
import Elem.S10_645__10_655
import Elem.S10_655__10_66
import Elem.S10_66__10_68

universe u
namespace LapEnergy
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
/-- **LE(G) ≥ (8/5) τ(G) if the mean degree `2m/|V|` is at most 5.90.** -/
theorem lapEnergy_ge_meanDegree_le_5_90 (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 5.90) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) 4.77 with h0 | h0
  · exact lapEnergy_ge_meanDegree_4 G h0
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (124/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S4_76__4_96.good G (by constructor <;> norm_num [El.S4_76__4_96.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (249/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S4_96__4_98.good G (by constructor <;> norm_num [El.S4_96__4_98.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (5) with h1 | h0
  · exact El.lapEnergy_of_good El.S4_98__5.good G (by constructor <;> norm_num [El.S4_98__5.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (501/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S5__5_01.good G (by constructor <;> norm_num [El.S5__5_01.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (521/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S5_01__5_21.good G (by constructor <;> norm_num [El.S5_01__5_21.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (541/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S5_21__5_41.good G (by constructor <;> norm_num [El.S5_21__5_41.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (561/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S5_41__5_61.good G (by constructor <;> norm_num [El.S5_41__5_61.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (581/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S5_61__5_81.good G (by constructor <;> norm_num [El.S5_61__5_81.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (587/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S5_81__5_87.good G (by constructor <;> norm_num [El.S5_81__5_87.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (589/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S5_87__5_89.good G (by constructor <;> norm_num [El.S5_87__5_89.s] at h0 h1 ⊢ <;> linarith)
  exact El.lapEnergy_of_good El.S5_89__5_9.good G (by constructor <;> norm_num [El.S5_89__5_9.s] at h0 h ⊢ <;> linarith)

set_option maxHeartbeats 2000000 in
/-- **LE(G) ≥ (8/5) τ(G) if the mean degree `2m/|V|` lies in `[6.04, 6.82]`.** -/
theorem lapEnergy_ge_meanDegree_6_04__6_82 (h0 : 6.04 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 6.82) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (307/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S6_04__6_14.good G (by constructor <;> norm_num [El.S6_04__6_14.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (317/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S6_14__6_34.good G (by constructor <;> norm_num [El.S6_14__6_34.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (327/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S6_34__6_54.good G (by constructor <;> norm_num [El.S6_34__6_54.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (337/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S6_54__6_74.good G (by constructor <;> norm_num [El.S6_54__6_74.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (339/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S6_74__6_78.good G (by constructor <;> norm_num [El.S6_74__6_78.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (34/5) with h1 | h0
  · exact El.lapEnergy_of_good El.S6_78__6_8.good G (by constructor <;> norm_num [El.S6_78__6_8.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1361/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S6_8__6_805.good G (by constructor <;> norm_num [El.S6_8__6_805.s] at h0 h1 ⊢ <;> linarith)
  exact El.lapEnergy_of_good El.S6_805__6_82.good G (by constructor <;> norm_num [El.S6_805__6_82.s] at h0 h ⊢ <;> linarith)

set_option maxHeartbeats 2000000 in
/-- **LE(G) ≥ (8/5) τ(G) if the mean degree `2m/|V|` lies in `[7.07, 7.77]`.** -/
theorem lapEnergy_ge_meanDegree_7_07__7_77 (h0 : 7.07 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 7.77) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (713/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_07__7_13.good G (by constructor <;> norm_num [El.S7_07__7_13.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (723/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_13__7_23.good G (by constructor <;> norm_num [El.S7_13__7_23.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (743/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_23__7_43.good G (by constructor <;> norm_num [El.S7_23__7_43.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (763/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_43__7_63.good G (by constructor <;> norm_num [El.S7_43__7_63.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (769/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_63__7_69.good G (by constructor <;> norm_num [El.S7_63__7_69.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (773/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_69__7_73.good G (by constructor <;> norm_num [El.S7_69__7_73.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1547/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_73__7_735.good G (by constructor <;> norm_num [El.S7_73__7_735.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (387/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_735__7_74.good G (by constructor <;> norm_num [El.S7_735__7_74.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (31/4) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_74__7_75.good G (by constructor <;> norm_num [El.S7_74__7_75.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (194/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S7_75__7_76.good G (by constructor <;> norm_num [El.S7_75__7_76.s] at h0 h1 ⊢ <;> linarith)
  exact El.lapEnergy_of_good El.S7_76__7_77.good G (by constructor <;> norm_num [El.S7_76__7_77.s] at h0 h ⊢ <;> linarith)

set_option maxHeartbeats 2000000 in
/-- **LE(G) ≥ (8/5) τ(G) if the mean degree `2m/|V|` lies in `[8.09, 8.74]`.** -/
theorem lapEnergy_ge_meanDegree_8_09__8_74 (h0 : 8.09 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 8.74) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (811/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_09__8_11.good G (by constructor <;> norm_num [El.S8_09__8_11.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (163/20) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_11__8_15.good G (by constructor <;> norm_num [El.S8_11__8_15.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (821/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_15__8_21.good G (by constructor <;> norm_num [El.S8_15__8_21.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (831/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_21__8_31.good G (by constructor <;> norm_num [El.S8_21__8_31.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (851/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_31__8_51.good G (by constructor <;> norm_num [El.S8_31__8_51.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (861/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_51__8_61.good G (by constructor <;> norm_num [El.S8_51__8_61.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (867/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_61__8_67.good G (by constructor <;> norm_num [El.S8_61__8_67.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (869/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_67__8_69.good G (by constructor <;> norm_num [El.S8_67__8_69.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1739/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_69__8_695.good G (by constructor <;> norm_num [El.S8_69__8_695.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1743/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_695__8_715.good G (by constructor <;> norm_num [El.S8_695__8_715.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1747/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S8_715__8_735.good G (by constructor <;> norm_num [El.S8_715__8_735.s] at h0 h1 ⊢ <;> linarith)
  exact El.lapEnergy_of_good El.S8_735__8_74.good G (by constructor <;> norm_num [El.S8_735__8_74.s] at h0 h ⊢ <;> linarith)

set_option maxHeartbeats 2000000 in
/-- **LE(G) ≥ (8/5) τ(G) if the mean degree `2m/|V|` lies in `[9.10, 9.71]`.** -/
theorem lapEnergy_ge_meanDegree_9_10__9_71 (h0 : 9.10 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 9.71) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (228/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_1__9_12.good G (by constructor <;> norm_num [El.S9_1__9_12.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (913/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_12__9_13.good G (by constructor <;> norm_num [El.S9_12__9_13.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (183/20) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_13__9_15.good G (by constructor <;> norm_num [El.S9_13__9_15.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (919/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_15__9_19.good G (by constructor <;> norm_num [El.S9_15__9_19.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (37/4) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_19__9_25.good G (by constructor <;> norm_num [El.S9_19__9_25.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (931/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_25__9_31.good G (by constructor <;> norm_num [El.S9_25__9_31.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (187/20) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_31__9_35.good G (by constructor <;> norm_num [El.S9_31__9_35.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (234/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_35__9_36.good G (by constructor <;> norm_num [El.S9_35__9_36.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1873/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_36__9_365.good G (by constructor <;> norm_num [El.S9_36__9_365.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1877/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_365__9_385.good G (by constructor <;> norm_num [El.S9_365__9_385.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1879/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_385__9_395.good G (by constructor <;> norm_num [El.S9_385__9_395.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1883/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_395__9_415.good G (by constructor <;> norm_num [El.S9_395__9_415.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1891/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_415__9_455.good G (by constructor <;> norm_num [El.S9_415__9_455.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1903/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_455__9_515.good G (by constructor <;> norm_num [El.S9_455__9_515.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1923/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_515__9_615.good G (by constructor <;> norm_num [El.S9_515__9_615.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1931/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_615__9_655.good G (by constructor <;> norm_num [El.S9_615__9_655.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1933/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_655__9_665.good G (by constructor <;> norm_num [El.S9_655__9_665.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (387/40) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_665__9_675.good G (by constructor <;> norm_num [El.S9_665__9_675.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (242/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_675__9_68.good G (by constructor <;> norm_num [El.S9_675__9_68.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (97/10) with h1 | h0
  · exact El.lapEnergy_of_good El.S9_68__9_7.good G (by constructor <;> norm_num [El.S9_68__9_7.s] at h0 h1 ⊢ <;> linarith)
  exact El.lapEnergy_of_good El.S9_7__9_71.good G (by constructor <;> norm_num [El.S9_7__9_71.s] at h0 h ⊢ <;> linarith)

set_option maxHeartbeats 2000000 in
/-- **LE(G) ≥ (8/5) τ(G) if the mean degree `2m/|V|` lies in `[10.11, 10.68]`.** -/
theorem lapEnergy_ge_meanDegree_10_11__10_68 (h0 : 10.11 ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (h : 2 * (G.edgeFinset.card : ℝ) / Fintype.card V ≤ 10.68) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1013/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_11__10_13.good G (by constructor <;> norm_num [El.S10_11__10_13.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (507/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_13__10_14.good G (by constructor <;> norm_num [El.S10_13__10_14.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (254/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_14__10_16.good G (by constructor <;> norm_num [El.S10_14__10_16.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (51/5) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_16__10_2.good G (by constructor <;> norm_num [El.S10_16__10_2.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (513/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_2__10_26.good G (by constructor <;> norm_num [El.S10_2__10_26.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (257/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_26__10_28.good G (by constructor <;> norm_num [El.S10_26__10_28.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1029/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_28__10_29.good G (by constructor <;> norm_num [El.S10_28__10_29.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (2059/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_29__10_295.good G (by constructor <;> norm_num [El.S10_29__10_295.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (103/10) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_295__10_3.good G (by constructor <;> norm_num [El.S10_295__10_3.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (258/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_3__10_32.good G (by constructor <;> norm_num [El.S10_3__10_32.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (517/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_32__10_34.good G (by constructor <;> norm_num [El.S10_32__10_34.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (259/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_34__10_36.good G (by constructor <;> norm_num [El.S10_34__10_36.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (519/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_36__10_38.good G (by constructor <;> norm_num [El.S10_36__10_38.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (52/5) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_38__10_4.good G (by constructor <;> norm_num [El.S10_38__10_4.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (521/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_4__10_42.good G (by constructor <;> norm_num [El.S10_4__10_42.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (261/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_42__10_44.good G (by constructor <;> norm_num [El.S10_42__10_44.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (523/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_44__10_46.good G (by constructor <;> norm_num [El.S10_44__10_46.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1047/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_46__10_47.good G (by constructor <;> norm_num [El.S10_46__10_47.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1049/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_47__10_49.good G (by constructor <;> norm_num [El.S10_47__10_49.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1053/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_49__10_53.good G (by constructor <;> norm_num [El.S10_49__10_53.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1059/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_53__10_59.good G (by constructor <;> norm_num [El.S10_53__10_59.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (1063/100) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_59__10_63.good G (by constructor <;> norm_num [El.S10_59__10_63.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (266/25) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_63__10_64.good G (by constructor <;> norm_num [El.S10_63__10_64.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (2129/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_64__10_645.good G (by constructor <;> norm_num [El.S10_64__10_645.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (2131/200) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_645__10_655.good G (by constructor <;> norm_num [El.S10_645__10_655.s] at h0 h1 ⊢ <;> linarith)
  rcases le_total (2 * (G.edgeFinset.card : ℝ) / Fintype.card V) (533/50) with h1 | h0
  · exact El.lapEnergy_of_good El.S10_655__10_66.good G (by constructor <;> norm_num [El.S10_655__10_66.s] at h0 h1 ⊢ <;> linarith)
  exact El.lapEnergy_of_good El.S10_66__10_68.good G (by constructor <;> norm_num [El.S10_66__10_68.s] at h0 h ⊢ <;> linarith)

/-- **All ranges together.** Let `c = 2m/|V|` be the mean degree of `G`. If `c` lies in one of the ranges of the hypothesis, then
`LE(G) ≥ (8/5) τ(G)`. `lapEnergy G` is the sum of `|μ_i - c|` over the eigenvalues `μ_i` of Mathlib's Laplacian matrix, and `τ(G) = |V| - α(G)`. -/
theorem lapEnergy_ge_small_meanDegree {c : ℝ} (hc : c = 2 * (G.edgeFinset.card : ℝ) / Fintype.card V)
    (h : c ≤ 5.90 ∨
      (6.04 ≤ c ∧ c ≤ 6.82) ∨
      (7.07 ≤ c ∧ c ≤ 7.77) ∨
      (8.09 ≤ c ∧ c ≤ 8.74) ∨
      (9.10 ≤ c ∧ c ≤ 9.71) ∨
      (10.11 ≤ c ∧ c ≤ 10.68)) :
    8 / 5 * ((Fintype.card V : ℝ) - G.indepNum) ≤ lapEnergy G := by
  subst hc
  rcases h with h | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
  · exact lapEnergy_ge_meanDegree_le_5_90 G h
  · exact lapEnergy_ge_meanDegree_6_04__6_82 G h0 h
  · exact lapEnergy_ge_meanDegree_7_07__7_77 G h0 h
  · exact lapEnergy_ge_meanDegree_8_09__8_74 G h0 h
  · exact lapEnergy_ge_meanDegree_9_10__9_71 G h0 h
  · exact lapEnergy_ge_meanDegree_10_11__10_68 G h0 h
end LapEnergy
#print axioms LapEnergy.lapEnergy_ge_meanDegree_le_5_90
#print axioms LapEnergy.lapEnergy_ge_meanDegree_6_04__6_82
#print axioms LapEnergy.lapEnergy_ge_meanDegree_7_07__7_77
#print axioms LapEnergy.lapEnergy_ge_meanDegree_8_09__8_74
#print axioms LapEnergy.lapEnergy_ge_meanDegree_9_10__9_71
#print axioms LapEnergy.lapEnergy_ge_meanDegree_10_11__10_68
#print axioms LapEnergy.lapEnergy_ge_small_meanDegree
