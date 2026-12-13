module

public import CriticalCollapse.Proofs.RrChainA.CenterSource
public import CriticalCollapse.Proofs.LocRi191.Backward

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set Geom LocRi191 Gcc258 CentreExt Ri211 RrChainA NCData Elem

/-- BNASM-B2. A point in the mixed
development strictly past the two characteristic edges of a strip determines
a full rectangle in the same development. The rectangle fields are the
original fields, and their radius partials agree up to the closed edges. -/
theorem bnasmB2_contained_rectangle {Λ uIn a X seam : ℝ}
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine A Ωd rd φd)
    {p : ℝ × ℝ} (hp : p ∈ d.domain) (hu : p.1 < a) (haseam : a < seam)
    (hseam : seam < p.2) :
    let Q := kR p.1 a seam p.2
    Q ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ Q d.lapse d.radius d.scalar ∧
      (∀ q ∈ Q, 0 < d.radius q) ∧
      EqOn (partialU Q d.radius) (partialU d.domain d.radius) Q ∧
      EqOn (partialV Q d.radius) (partialV d.domain d.radius) Q := by
  intro Q
  have hpK := d.sub hp
  have hsub : Q ⊆ d.domain := by
    intro q hq
    refine d.past.2 p hp q ⟨hpK.1.trans hq.1.1, hq.1.2,
      hq.1.2.trans (haseam.le.trans hq.2.1), hq.2.2.trans hpK.2.2.2⟩ ⟨hq.1.1, hq.2.2⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hseam)
  refine ⟨hsub, Model2.isDoubleNullSolution_mono d.solution hsub hQ, ?_, ?_, ?_⟩
  · intro q hq
    exact d.positive q (hsub hq) (ne_of_lt (hq.1.2.trans_lt (haseam.trans_le hq.2.1)))
  · intro q hq
    exact Model2.partialU_subset hsub hQ hq
      (d.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))
  · intro q hq
    exact Model2.partialV_subset hsub hQ hq
      (d.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))

/-- BNASM-B2. A regional solution
with the attained incoming and outgoing data agrees on its whole
backward rectangle with the original mixed solution. In particular a
lapse upper bound for the regional solution applies at the chosen point. -/
theorem bnasmB2_contained_rectangle_identification {Λ uIn a X seam : ℝ}
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine A Ωd rd φd)
    {p : ℝ × ℝ} (hp : p ∈ d.domain) (hu : p.1 < a) (haseam : a < seam)
    (hseam : seam < p.2) {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (kR p.1 a seam p.2) Ω r φ)
    (hpos : ∀ q ∈ kR p.1 a seam p.2, 0 < r q)
    (htr : ∀ q ∈ dataR p.1 a seam p.2,
      d.lapse q = Ω q ∧ d.radius q = r q ∧ d.scalar q = φ q) :
    EqOn d.lapse Ω (kR p.1 a seam p.2) ∧
      EqOn d.radius r (kR p.1 a seam p.2) ∧ EqOn d.scalar φ (kR p.1 a seam p.2) := by
  obtain ⟨_,hd,hdpos,_,_⟩ := bnasmB2_contained_rectangle d hp hu haseam hseam
  have hout (v : ℝ) (hv : v ∈ uIcc seam p.2) :=
    htr (a,v) (Or.inl ⟨rfl,by rwa [uIcc_of_le hseam.le] at hv⟩)
  have hin (u : ℝ) (hv : u ∈ uIcc a p.1) :=
    htr (u,seam) (Or.inr ⟨by rwa [uIcc_of_ge hu.le] at hv,rfl⟩)
  have hQ : uIcc a p.1 ×ˢ uIcc seam p.2 = kR p.1 a seam p.2 := by
    rw [uIcc_of_ge hu.le,uIcc_of_le hseam.le,kR]
  have hId := Bnc181.bnc04_rectangle_eq hu.ne' hseam.ne
    (gtContU_solution_two hd) (gtContU_solution_two hsol) hQ.le
    (fun q hq => hdpos q (hQ.le hq)) (fun q hq => hpos q (hQ.le hq)) hout hin
  rw [hQ] at hId
  exact ⟨fun q hq => (hId q hq).1, fun q hq => (hId q hq).2.1, fun q hq => (hId q hq).2.2⟩

/-- BNASM-B2, centre part of Region I. In the
centre-gauge portion of the actual mixed chart, its maximal development
agrees at every attained point with the smooth Region I reference. The
fixed-epsilon estimate uses the reference lapse bound on that triangle. -/
theorem bnasmB2_regionI_below_cone {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : 0 < η) :
    ∃ U > 0, ∃ cap > 0, ∃ C > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ ε : ℝ, 0 < ε → ε < cap → uIn < uEps ε →
    ∀ X : ℝ, ∀ Ωd rd φd : ℝ × ℝ → ℝ,
    let a := uEps ε
    let ce := cEps c ε
    ∀ d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine
      (phiCenterLog ce) Ωd rd φd,
    ∀ p ∈ d.domain ∩ regionIEps uIn a c Λ ε,
      p.2 ≤ a → d.lapse p ≤ C*(|uIn|/|a|)^(ce^2) := by
  obtain ⟨_,_,C,hC,U,hU,_,_,_,_,cap,hcap,_,_,get⟩ := rr63a_source hn hΛ hη
  refine ⟨U,hU,cap,hcap,C,hC,?_⟩
  intro c hc uIn hu huU ε hε he htime X Ωd rd φd a ce d p hp hva
  obtain ⟨_, Ω, r, φ, hS, hRef⟩ := get c hc uIn hu huU ε hε he htime
  have hpS := hS.1 ⟨hp.2,hva⟩
  have htri : centreTriangle p.1 p.2 ⊆ d.domain := by
    intro q hq
    have hpK := d.sub hp.1
    exact d.past.2 p hp.1 q ⟨hpK.1.trans hq.1, hq.2.1.trans (hq.2.2.trans hva),
      hq.2.1, hq.2.2.trans hpK.2.2.2⟩ ⟨hq.1,hq.2.2⟩
  have htriR := riaEs_region_triangle (sq_nonneg ce)
    (rrP_curveCoefficient_pos (c := c) (eps := ε) hΛ) hpS
  have hAgree := gtContC_compareAt (a := phiCenterLog ce) hΛ d.solution (hRef.1 3 (by decide))
    hp.2.2.2.1 htri htriR
    (fun q hq hlt => d.positive q hq hlt.ne)
    (fun q hq hlt => lt_of_le_of_ne ((hRef.2.1).1 q hq).1
      (fun heq => hlt.ne (((hRef.2.1).1 q hq).2.mp heq.symm)))
    (fun t ht => d.centre (t,t) ⟨htri ⟨ht.1,le_rfl,ht.2⟩,rfl⟩)
    (fun t ht => by
      have hm := htriR (show (t,t) ∈ centreTriangle p.1 p.2 from ⟨ht.1,le_rfl,ht.2⟩)
      have hh := (hRef.2.1).2 (t,t) hm rfl
      exact ⟨((hRef.2.1).1 (t,t) hm).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hBound,_⟩ := hRef.2.2.2.2.2.2.1 p hpS
  have ha : a < 0 := uEps_neg hε
  have hAbsU : |p.1| ≤ |uIn| := by
    rw [abs_of_neg ((d.sub hp.1).2.1.trans_lt ha), abs_of_neg hu]
    exact neg_le_neg (d.sub hp.1).1
  have hAbsV : |a| ≤ |p.2| := by
    rw [abs_of_neg ha,abs_of_neg (hva.trans_lt ha)]
    exact neg_le_neg hva
  have hRatio := div_le_div₀ (abs_nonneg uIn) hAbsU (abs_pos.mpr ha.ne) hAbsV
  rw [hAgree.1]
  exact hBound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (abs_nonneg _)) hRatio (sq_nonneg ce)) hC.le)

end CriticalCollapse.BnChainA
