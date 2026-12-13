module

public import CriticalCollapse.Proofs.B03265.CornerOrderTwoActual
public import CriticalCollapse.Proofs.Defs146.Axc2bIntegralRows

@[expose] public section
namespace CriticalCollapse.B03265
open Set Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, order-two absorption:
two coupled bounded rows with two-step norm at most one half give an
explicit bound for M, followed by the Q1 and triangular P1 bounds. -/
theorem bnc0903_twoRow_apriori {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A B C : E →L[ℝ] E)
    (hloop : ‖A.comp B‖ ≤ (1/2:ℝ)) {m q p bm bq bp : E}
    (hm : m=A q+bm) (hq : q=B m+bq) (hp : p=C m+bp) :
    ‖m‖ ≤ 2*(‖A‖*‖bq‖+‖bm‖) ∧
      ‖q‖ ≤ ‖B‖*(2*(‖A‖*‖bq‖+‖bm‖))+‖bq‖ ∧
      ‖p‖ ≤ ‖C‖*(2*(‖A‖*‖bq‖+‖bm‖))+‖bp‖ := by
  have hnorm : ‖A (B m)‖ ≤ (1/2:ℝ)*‖m‖ :=
    ((A.comp B).le_opNorm m).trans (mul_le_mul_of_nonneg_right hloop (norm_nonneg m))
  have htri : ‖m‖ ≤ ‖A (B m)‖+‖A‖*‖bq‖+‖bm‖ := by
    calc
      ‖m‖ = ‖A (B m)+A bq+bm‖ := by rw [← map_add,← hq,← hm]
      _ ≤ ‖A (B m)‖+‖A bq‖+‖bm‖ := (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by gcongr; exact A.le_opNorm bq
  have hm' : ‖m‖ ≤ 2*(‖A‖*‖bq‖+‖bm‖) := by linarith
  refine ⟨hm',?_,?_⟩
  · rw [hq]
    exact (norm_add_le _ _).trans (add_le_add
      ((B.le_opNorm m).trans (mul_le_mul_of_nonneg_left hm' (norm_nonneg B))) le_rfl)
  · rw [hp]
    exact (norm_add_le _ _).trans (add_le_add
      ((C.le_opNorm m).trans (mul_le_mul_of_nonneg_left hm' (norm_nonneg C))) le_rfl)

/-- Graph node BNC09-03, order-two row constants:
the bootstrap slope bounds m≥1/4 and M/m≤2 control both edge operators,
all half-power source operators, and the mixed source operator uniformly. -/
theorem bnc0903_secondRow_norms {c η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (hm : (1/4:ℝ) ≤ m) (hρ : M/m ≤ 2) :
    (∀ v : Bool, ∀ q : ℝ, ∀ hq : 0 < q, ‖edgeRow hη g v hq‖ ≤ 1) ∧
    ‖geometricRow hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num)‖ ≤ 1 ∧
    ‖geometricRow hη g false (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num)‖ ≤ 6 ∧
    ‖geometricRow hη g true (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num)‖ ≤ 6 ∧
    (∀ v : Bool, ‖sourceRow hη g v (show (0:ℝ)<1 by norm_num)‖ ≤ 8) ∧
    ‖sourceRow hη g true (show (0:ℝ)<3 by norm_num)‖ ≤ 8 := by
  have hinv : 1/m ≤ 4 := (div_le_iff₀ g.lower_pos).2 (by nlinarith)
  have hdiv (v : Bool) : ‖divideSlope g v‖ ≤ 4 :=
    (bnc0904_boundedMultiplier_norm _ _ _ _).trans hinv
  have hgeo (v : Bool) (q ell : ℝ) (hq : 0 < q) (hell : 0 ≤ ell) :=
    bnc0904_geometricRow_norm hη g v hq hell
  have hs (v : Bool) (q : ℝ) (hq : 0 < q) (hge : 1 ≤ q) :
      ‖sourceRow hη g v hq‖ ≤ 8 := by
    have hg : ‖geometricRow hη g v hq (show (0:ℝ)≤1 by norm_num)‖ ≤ 2 := by
      have hh := hgeo v q 1 hq (by norm_num)
      have hquot : (M/m)/q ≤ 2 := (div_le_iff₀ hq).2 (by nlinarith)
      exact hh.trans (by simpa only [one_mul] using hquot)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hg (hdiv v) (norm_nonneg _) (by norm_num)).trans (by norm_num))
  refine ⟨fun v q hq => bnc0904_boundedMultiplier_norm _ _ _ _,?_,?_,?_,
    fun v => hs v 1 (by norm_num) le_rfl,hs true 3 (by norm_num) (by norm_num)⟩
  · exact (hgeo true 3 1 (by norm_num) (by norm_num)).trans (by nlinarith)
  · exact (hgeo false 1 3 (by norm_num) (by norm_num)).trans (by nlinarith)
  · exact (hgeo true 1 3 (by norm_num) (by norm_num)).trans (by nlinarith)

/-- Graph node BNC09-03, order-two a priori estimate:
for the genuine AXC2b rows, uniformly bounded edges and lower sources
give uniform bounds on all three scalar second derivatives. -/
theorem bnc0903_secondSystem_bound {c η m M B L : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (hm : (1/4:ℝ) ≤ m) (hρ : M/m ≤ 2)
    (hloop : ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num)).comp
        (geometricRow hη g false (show (0:ℝ)<1 by norm_num)
          (show (0:ℝ)≤3 by norm_num))‖ ≤ (1/2:ℝ))
    (T Q1 P1 eM eQ eP L1 L2 : QuadrantFields c η)
    (_hB : 0 ≤ B) (_hL : 0 ≤ L)
    (heM : ‖eM‖ ≤ B) (heQ : ‖eQ‖ ≤ B) (heP : ‖eP‖ ≤ B)
    (hL1 : ‖L1‖ ≤ L) (hL2 : ‖L2‖ ≤ L)
    (hT : T = geometricRow hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num) Q1 +
      (edgeRow hη g true (show (0:ℝ)<3 by norm_num) eM +
        sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2))
    (hQ : Q1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) T +
      (edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
        sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2))
    (hP : P1 = geometricRow hη g true (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) T +
      (edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
        sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1)) :
    ‖T‖ ≤ 4*B+32*L ∧ ‖Q1‖ ≤ 25*B+200*L ∧ ‖P1‖ ≤ 25*B+200*L := by
  obtain ⟨hedge,hA,hQop,hPop,hsource,hMsource⟩ := bnc0903_secondRow_norms hη g hm hρ
  have hEdge (v : Bool) (q : ℝ) (hq : 0 < q) (e : QuadrantFields c η) (he : ‖e‖ ≤ B) :
      ‖edgeRow hη g v hq e‖ ≤ B := by
    exact ((edgeRow hη g v hq).le_opNorm e).trans
      ((mul_le_mul (hedge v q hq) he (norm_nonneg e) (by norm_num)).trans (by simp))
  have hSource (v : Bool) (f : QuadrantFields c η) (hf : ‖f‖ ≤ L) :
      ‖sourceRow hη g v (show (0:ℝ)<1 by norm_num) f‖ ≤ 8*L :=
    ((sourceRow hη g v (show (0:ℝ)<1 by norm_num)).le_opNorm f).trans
      (mul_le_mul (hsource v) hf (norm_nonneg f) (by norm_num))
  have hS2 : ‖sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2‖ ≤ 8*L :=
    ((sourceRow hη g true (show (0:ℝ)<3 by norm_num)).le_opNorm L2).trans
      (mul_le_mul hMsource hL2 (norm_nonneg L2) (by norm_num))
  have hbM := (norm_add_le _ _).trans
    (add_le_add (hEdge true 3 (by norm_num) eM heM) hS2)
  have hbQ := (norm_sub_le _ _).trans
    (add_le_add (hEdge false 1 (by norm_num) eQ heQ) (hSource false L2 hL2))
  have hbP := (norm_add_le _ _).trans
    (add_le_add (hEdge true 1 (by norm_num) eP heP) (hSource true L1 hL1))
  obtain ⟨h1,h2,h3⟩ := bnc0903_twoRow_apriori _ _ _ hloop hT hQ hP
  have h1' : ‖T‖ ≤ 4*B+32*L := by
    calc
      _ ≤ 2*(1*(B+8*L)+(B+8*L)) := h1.trans (by gcongr)
      _ = _ := by ring
  refine ⟨h1',?_,?_⟩
  · calc
      ‖Q1‖ = ‖_+_‖ := congrArg Norm.norm hQ
      _ ≤ _ := norm_add_le _ _
      _ ≤ 6*(4*B+32*L)+(B+8*L) := by
        gcongr
        exact ((geometricRow hη g false (show (0:ℝ)<1 by norm_num)
          (show (0:ℝ)≤3 by norm_num)).le_opNorm T).trans
            (mul_le_mul hQop h1' (norm_nonneg T) (by norm_num))
      _ = _ := by ring
  · calc
      ‖P1‖ = ‖_+_‖ := congrArg Norm.norm hP
      _ ≤ _ := norm_add_le _ _
      _ ≤ 6*(4*B+32*L)+(B+8*L) := by
        gcongr
        exact ((geometricRow hη g true (show (0:ℝ)<1 by norm_num)
          (show (0:ℝ)≤3 by norm_num)).le_opNorm T).trans
            (mul_le_mul hPop h1' (norm_nonneg T) (by norm_num))
      _ = _ := by ring

end CriticalCollapse.B03265
