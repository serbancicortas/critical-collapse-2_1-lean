module

public import CriticalCollapse.Proofs.RrChainC.FirstStripActualCorrectedSide
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.Model2.Restrict
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set Geom RrChainB RrChainC GammaCe

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2). A closed outgoing
slab of the covered mixed domain has unique within-domain derivatives,
including at points where it meets the matching curve. -/
theorem rr64b2Sides_mixedSlabUniqueDiff {uIn a b l h : ℝ}
    (hu : uIn < a) (hlh : l < h) (hah : a ≤ h) (hhb : h ≤ b) :
    UniqueDiffOn ℝ (kM uIn a b ∩ (Prod.snd ⁻¹' Icc l h)) := by
  let D := kM uIn a b ∩ (Prod.snd ⁻¹' Icc l h)
  let A : Set (ℝ × ℝ) := Icc uIn a ×ˢ Icc l h
  let B := {p : ℝ × ℝ | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) p ≤ 0}
  have hEq : D = A ∩ B := by
    ext p
    change (uIn ≤ p.1 ∧ p.1 ≤ a ∧ p.1 ≤ p.2 ∧ p.2 ≤ b) ∧ l ≤ p.2 ∧ p.2 ≤ h ↔
      ((uIn ≤ p.1 ∧ p.1 ≤ a) ∧ (l ≤ p.2 ∧ p.2 ≤ h)) ∧ p.1-p.2 ≤ 0
    constructor
    · intro H
      exact ⟨⟨⟨H.1.1,H.1.2.1⟩,H.2⟩,sub_nonpos.mpr H.1.2.2.1⟩
    · intro H
      exact ⟨⟨H.1.1.1,H.1.1.2,sub_nonpos.mp H.2,H.1.2.2.trans hhb⟩,H.1.2⟩
  have hConv : Convex ℝ D := by
    rw [hEq]
    exact (convex_Icc _ _).prod (convex_Icc l h) |>.inter
      (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  apply uniqueDiffOn_convex hConv
  let x := (uIn+a)/2
  let y := (max x l+h)/2
  have hxu : uIn < x := by dsimp only [x]; linarith
  have hxa : x < a := by dsimp only [x]; linarith
  have hmax : max x l < h := max_lt (hxa.trans_le hah) hlh
  have hxy : x < y := by dsimp only [y]; linarith only [hmax,le_max_left x l]
  have hly : l < y := by dsimp only [y]; linarith only [hmax,le_max_right x l]
  have hyh : y < h := by dsimp only [y]; linarith only [hmax]
  let O := (Ioo uIn a ×ˢ Ioo l h) ∩ {p : ℝ × ℝ | p.1 < p.2}
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_fst continuous_snd)
  have hOD : O ⊆ D := fun p hp =>
    ⟨⟨hp.1.1.1.le,hp.1.1.2.le,hp.2.le,hp.1.2.2.le.trans hhb⟩,hp.1.2.1.le,hp.1.2.2.le⟩
  exact ⟨(x,y),interior_maximal hOD hO ⟨⟨⟨hxu,hxa⟩,hly,hyh⟩,hxy⟩⟩

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §2). On a closed smooth
side, the covered mixed development gives a common corrected chart
for the Region I matching fibre and the first strip. -/
theorem rr64b2Sides_mixedSlabSolution {uIn a b l h eps Λ m : ℝ}
    (C : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    (hu : uIn < a) (hlh : l < h) (hah : a ≤ h) (hhb : h ≤ b)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hCover : kM uIn a b ⊆ D) :
    let q := 1/(2*m)
    let Q := fun v : ℝ => -|v|^q
    let v := outgoingPowerInverse m
    let H := fun t => eps*(2-eps)*Real.log (2*partialV C.domain C.radius (a,t))
    let E := fun t => if Q a < t then H (v t) else H (v (Q a))
    let F := renormalizedV E (Q b)
    let J := Icc (Q l) (Q h)
    let S := kM uIn a b ∩ (Prod.snd ⁻¹' Icc l h)
    let w := fun p : ℝ × ℝ => (p.1,v (Function.invFunOn F J p.2))
    let chart := fun p : ℝ × ℝ => (p.1,F (Q p.2))
    let T := chart '' S
    let Ωhat := fun p => Ω (w p)/(q*(-(w p).2)^(q-1)*Real.exp (E (Function.invFunOn F J p.2)))
    (h ≤ a ∨ a ≤ l) → IsDoubleNullSolution 3 Λ T Ωhat (r ∘ w) (φ ∘ w) ∧
    ∀ p ∈ S, w (chart p) = p ∧
      Ωhat (chart p) = (2*m*|Q p.2|^(2*m-1)*Ω p)*Real.exp (-E (Q p.2)) := by
  intro q Q v H E F J S w chart T Ωhat hSide
  have hh := hhb.trans_lt hb
  have hl := hlh.trans hh
  have ha := C.hab.trans hb
  have hQ : StrictMonoOn Q (Iio 0) := by
    intro x hx y hy hxy
    dsimp only [Q]
    rw [abs_of_neg hx,abs_of_neg hy]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) (by dsimp only [q]; positivity))
  have hJ₀ := hQ hl hh hlh
  have hJ : J.Nontrivial := ⟨Q l,⟨le_rfl,hJ₀.le⟩,Q h,⟨hJ₀.le,le_rfl⟩,hJ₀.ne⟩
  let A := min (Q l) (Q a)
  have hSolS := Model2.isDoubleNullSolution_mono hSol (inter_subset_left.trans hCover)
    (rr64b2Sides_mixedSlabUniqueDiff hu hlh hah hhb)
  apply rr64b2Sides_actualCorrectedSolution C hb hm hSolS
    (fun p hp => hp.2.2.trans_lt hh) ordConnected_Icc hJ
    (min_le_right _ _) (Icc_subset_Icc (min_le_left _ _) (hQ.monotoneOn hh hb hhb))
  · rcases hSide with hLeft | hRight
    · exact Or.inl fun x hx => hx.2.trans (hQ.monotoneOn hh ha hLeft)
    · exact Or.inr fun x hx => (hQ.monotoneOn ha hl hRight).trans hx.1
  · intro p hp
    have hv := hp.2.2.trans_lt hh
    exact ⟨hQ.monotoneOn hl hv hp.2.1,hQ.monotoneOn hv hh hp.2.2⟩

end CriticalCollapse.FrontierW74
