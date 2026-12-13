module

public import CriticalCollapse.Proofs.Goursat.GT17
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Rrx294.StripBootstrap
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Rrx294

/-- STRIP2-B (STRIP2-CLOSE, closed-strip source identification).
Every supplied solution with both full characteristic traces of a
positive-radius solution has positive radius. A first nonpositive
point would be approached by strictly positive-radius rectangles
with the same data, on which characteristic uniqueness applies. -/
theorem strip2B_suppliedRadiusPositive {Λ uIn t V : ℝ}
    {Ω r φ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ} (_hu : uIn < t) (_hV : V < 0) :
    let S := strip2 uIn t V
    IsDoubleNullSolution 3 Λ S Ω r φ →
    IsDoubleNullSolution 3 Λ S Ω₀ r₀ φ₀ →
    (∀ p ∈ S, 0 < r₀ p) →
    (∀ w ∈ Icc V 0, Ω (t,w) = Ω₀ (t,w) ∧ r (t,w) = r₀ (t,w) ∧ φ (t,w) = φ₀ (t,w)) →
    (∀ u ∈ Icc uIn t, Ω (u,V) = Ω₀ (u,V) ∧ r (u,V) = r₀ (u,V) ∧ φ (u,V) = φ₀ (u,V)) →
    ∀ p ∈ S, 0 < r p := by
  have hu := _hu
  have hV := _hV
  intro S hSol hSol₀ hPos₀ hOut hIn p hp
  by_contra! hpBad
  have hS : S = Icc uIn t ×ˢ Icc V 0 := by
    ext z
    simp only [S,strip2,mem_ofPred_eq,mem_prod,mem_Icc]
    tauto
  have hCompact : IsCompact S := by
    rw [hS]
    exact isCompact_Icc.prod isCompact_Icc
  let Z := S ∩ r ⁻¹' Iic 0
  have hZ : IsCompact Z :=
    hSol.2.2.2.1.continuousOn.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hCompact 0
  let tOrder := fun q : ℝ × ℝ => t-q.1+q.2-V
  have hOrder : Continuous tOrder := by fun_prop
  obtain ⟨q,hq,hMin⟩ := hZ.exists_isMinOn ⟨p,hp,hpBad⟩ hOrder.continuousOn
  have hqS : q ∈ S := hq.1
  have hqBad : r q ≤ 0 := hq.2
  have hqU : q.1 < t := lt_of_le_of_ne hqS.2.1 fun eq => by
    have hout := (hOut q.2 hqS.2.2).2.1
    have rhs : r q = r₀ q := by rw [show q = (t,q.2) from Prod.ext eq rfl, hout]
    have hr : 0 < r q := by rw [rhs]; exact hPos₀ q hqS
    exact (not_lt_of_ge hqBad) hr
  have hqV : V < q.2 := lt_of_le_of_ne hqS.2.2.1 fun eq => by
    have hin := (hIn q.1 ⟨hqS.1,hqS.2.1⟩).2.1
    have rhs : r q = r₀ q := by rw [show q = (q.1,V) from Prod.ext rfl eq.symm, hin]
    have hr : 0 < r q := by rw [rhs]; exact hPos₀ q hqS
    exact (not_lt_of_ge hqBad) hr
  let path := fun x : ℝ => (t+x*(q.1-t),V+x*(q.2-V))
  have hPath : Continuous path := by fun_prop
  have hAt : path 1 = q := by
    apply Prod.ext <;> dsimp only [path] <;> ring
  have hLine x (hx : x ∈ Icc (0:ℝ) 1) : path x ∈ S := by
    have hsu : q.1 ≤ (path x).1 ∧ (path x).1 ≤ t := by
      constructor <;> dsimp only [path] <;> nlinarith only [hqU,hx.1,hx.2]
    have hsv : V ≤ (path x).2 ∧ (path x).2 ≤ q.2 := by
      constructor <;> dsimp only [path] <;> nlinarith only [hqV,hx.1,hx.2]
    exact ⟨hqS.1.trans hsu.1,hsu.2,hsv.1,hsv.2.trans hqS.2.2.2⟩
  have equality (x : ℝ) (hx : x ∈ Ioo 0 1) : r (path x) = r₀ (path x) := by
    let z := path x
    have hz := hLine x (Ioo_subset_Icc_self hx)
    have hzu : z.1 < t := by dsimp only [z,path]; nlinarith only [hx.1,hqU]
    have hzv : V < z.2 := by dsimp only [z,path]; nlinarith only [hx.1,hqV]
    let Q := uIcc t z.1 ×ˢ uIcc V z.2
    have hQ : Q = Icc z.1 t ×ˢ Icc V z.2 := by
      change uIcc t z.1 ×ˢ uIcc V z.2 = _
      rw [uIcc_of_ge hzu.le,uIcc_of_le hzv.le]
    have sub : Q ⊆ S := by
      rw [hQ]
      rintro y ⟨hy₁,hy₂⟩
      exact ⟨hz.1.trans hy₁.1,hy₁.2,hy₂.1,hy₂.2.trans hz.2.2.2⟩
    have hUnique : UniqueDiffOn ℝ Q := by
      rw [hQ]
      exact (uniqueDiffOn_Icc hzu).prod (uniqueDiffOn_Icc hzv)
    have zmem : z ∈ Q := by rw [hQ]; exact ⟨⟨le_rfl,hzu.le⟩,hzv.le,le_rfl⟩
    have hR : ∀ y ∈ Q, 0 < r y := by
      intro y hy
      by_contra! hr
      have hGe : tOrder q ≤ tOrder y := hMin ⟨sub hy,hr⟩
      have hy' := hy
      rw [hQ] at hy'
      have hLt : tOrder z < tOrder q := by dsimp only [tOrder,z,path]; nlinarith only [hx.2,hqU,hqV]
      dsimp only [tOrder] at hGe hLt
      linarith only [hGe,hLt,hy'.1.1,hy'.2.2]
    have hQCompact : IsCompact Q := by rw [hQ]; exact isCompact_Icc.prod isCompact_Icc
    obtain ⟨y,hy,hMin⟩ := hQCompact.exists_isMinOn ⟨z,zmem⟩ (hSol.2.2.2.1.continuousOn.mono sub)
    obtain ⟨y₀,hy₀,hMin₀⟩ := hQCompact.exists_isMinOn ⟨z,zmem⟩ (hSol₀.2.2.2.1.continuousOn.mono sub)
    let ρ := min (r y) (r₀ y₀)
    have hρ : 0 < ρ := lt_min (hR y hy) (hPos₀ y₀ (sub hy₀))
    have same := Goursat.gt17_uniqueness_doubleNull hρ
      (Model2.isDoubleNullSolution_mono hSol sub hUnique)
      (Model2.isDoubleNullSolution_mono hSol₀ sub hUnique)
      (fun _ hw => (min_le_left _ _).trans (hMin hw))
      (fun _ hw => (min_le_right _ _).trans (hMin₀ hw))
      (fun w hw => hOut w (by rw [uIcc_of_le hzv.le] at hw; exact ⟨hw.1,hw.2.trans hz.2.2.2⟩))
      (fun u hw => hIn u (by rw [uIcc_of_ge hzu.le] at hw; exact ⟨hz.1.trans hw.1,hw.2⟩))
    exact (same z zmem).2.1
  have hDiff : ContinuousOn (fun x => r (path x)-r₀ (path x)) (Icc (0:ℝ) 1) :=
    ((hSol.2.2.2.1.continuousOn.sub hSol₀.2.2.2.1.continuousOn).comp hPath.continuousOn hLine)
  have hCl : (1:ℝ) ∈ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
  have hg := ContinuousWithinAt.closure_le hCl continuousWithinAt_const
    ((hDiff 1 ⟨zero_le_one,le_rfl⟩).mono Ioo_subset_Icc_self)
    (fun x hx => by rw [equality x hx,sub_self])
  change 0 ≤ r (path 1)-r₀ (path 1) at hg
  rw [hAt] at hg
  linarith only [hPos₀ q hqS,hqBad,hg]

end CriticalCollapse.RrChainC
