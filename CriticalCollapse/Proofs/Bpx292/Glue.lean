module

public import CriticalCollapse.Proofs.Bpx292.StripOverlap
public import CriticalCollapse.Proofs.LocRi191.Gluing
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- BP-EXIST-lam, step 4: glue the
background below `vStar` to the positive-radius Goursat strip. This proves
relative openness, the past-set condition, the full initial-cone condition,
classical within-domain regularity, the equations and regular centre. -/
theorem bpExistLam_glue {Λ R vStar v0 η : ℝ}
    (hv : 0 < vStar) (hvr : vStar < 2 * R) (hv0 : 0 < v0)
    (hv0v : v0 < vStar) (hη : 0 < η) (hηv : η < v0)
    {φ₀ : ℝ → ℝ} (hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 R))
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) {ΩS rS φS : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Icc 0 η ×ˢ Icc v0 (2 * R)) ΩS rS φS)
    (hrpos : ∀ p ∈ Icc 0 η ×ˢ Icc v0 (2 * R), v0 / 4 ≤ rS p)
    (hleft : ∀ v ∈ Icc v0 (2 * R), ΩS (0, v) = Real.exp (coneLogLapse R (phiLam φ₀ vStar lam) v) ∧
      rS (0, v) = v / 2 ∧ φS (0, v) = phiLam φ₀ vStar lam (v / 2))
    (hbottom : ∀ u ∈ Icc 0 η, ΩS (u, v0) = Ω0 (u, v0) ∧ rS (u, v0) = r0 (u, v0) ∧
      φS (u, v0) = φ0Dev (u, v0)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ R (phiLam φ₀ vStar lam)
        ((D₀ ∩ {p | p.2 < vStar}) ∪ {p ∈ domainOfDependence R | p.1 < η ∧ v0 < p.2}) Ω r φ := by
  classical
  let T := domainOfDependence R
  let E := D₀ ∩ {p | p.2 < vStar}
  let W := {p ∈ T | p.1 < η ∧ v0 < p.2}
  let Q := Icc 0 η ×ˢ Icc v0 (2 * R)
  let S := E ∪ W
  obtain ⟨U0, hU0, hDU0⟩ := hd0.2.2.1
  let UE := U0 ∩ {p : ℝ × ℝ | p.2 < vStar}
  let OW := {p : ℝ × ℝ | p.1 < η ∧ v0 < p.2}
  have hUE : IsOpen UE := hU0.inter (isOpen_lt continuous_snd continuous_const)
  have hOW : IsOpen OW := (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const continuous_snd)
  have hEform : E = UE ∩ T := by
    ext p
    simp [E, UE, T, hDU0, and_assoc, and_comm]
  have hWform : W = OW ∩ T := by
    ext p
    exact ⟨fun hp => ⟨hp.2, hp.1⟩, fun hp => ⟨hp.2, hp.1⟩⟩
  have hSform : S = (UE ∪ OW) ∩ T := by
    dsimp only [S]
    rw [hEform, hWform, union_inter_distrib_right]
  have hST : S ⊆ T := hSform ▸ inter_subset_right
  have hQT : Q ⊆ T := by
    intro p hp
    exact ⟨hp.1.1, hp.1.2.trans (hηv.le.trans hp.2.1), hp.2.2⟩
  have hWQ : W ⊆ Q := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.2.1.le⟩, hp.2.2.le, hp.1.2.2⟩
  have hEU : UniqueDiffOn ℝ E := by
    rw [hEform, inter_comm]
    exact (CentreExt.uniqueDiffOn_centreTriangle (show 0 < 2 * R by linarith [hd0.1])).inter hUE
  have hSU : UniqueDiffOn ℝ S := by
    rw [hSform, inter_comm]
    exact (CentreExt.uniqueDiffOn_centreTriangle (show 0 < 2 * R by linarith [hd0.1])).inter
      (hUE.union hOW)
  have hsE := Model2.isDoubleNullSolution_mono hd0.2.2.2.2.2.1
    (inter_subset_left : E ⊆ D₀) hEU
  have hover := bpExistLam_stripOverlap hv hvr hv0 hv0v hη hηv hφ₀ hd0 hD₀Dom lam hs hrpos hleft hbottom
  let Ω : ℝ × ℝ → ℝ := fun p => if p ∈ E then Ω0 p else ΩS p
  let r : ℝ × ℝ → ℝ := fun p => if p ∈ E then r0 p else rS p
  let φ : ℝ × ℝ → ℝ := fun p => if p ∈ E then φ0Dev p else φS p
  have hΩE : EqOn Ω Ω0 E := fun p hp => by simp [Ω, hp]
  have hrE : EqOn r r0 E := fun p hp => by simp [r, hp]
  have hφE : EqOn φ φ0Dev E := fun p hp => by simp [φ, hp]
  have hQfields : ∀ p ∈ Q, Ω p = ΩS p ∧ r p = rS p ∧ φ p = φS p := by
    intro p hp
    by_cases hpe : p ∈ E
    · obtain ⟨he1, he2, he3⟩ := hover p hp hpe.2
      exact ⟨(hΩE hpe).trans he1.symm, (hrE hpe).trans he2.symm, (hφE hpe).trans he3.symm⟩
    · simp only [Ω, r, φ, ite_eq_right hpe, and_self]
  have hEgerm : ∀ {p}, p ∈ E → E =ᶠ[𝓝 p] S := by
    intro p hp
    apply CextO.set_germ_of_mem_nhdsWithin (subset_union_left : E ⊆ S)
    refine mem_nhdsWithin.mpr ⟨UE, hUE, (hEform ▸ hp : p ∈ UE ∩ T).1, ?_⟩
    intro q hq
    rw [hEform]
    exact ⟨hq.1, hST hq.2⟩
  have hQgerm : ∀ {p}, p ∈ W → Q =ᶠ[𝓝 p] S := by
    intro p hp
    have hpO : p ∈ OW := hp.2
    filter_upwards [hOW.mem_nhds hpO] with q hq
    apply propext
    constructor
    · intro hqQ
      exact Or.inr ⟨hQT hqQ, hq⟩
    · intro hqS
      exact hWQ ⟨hST hqS, hq⟩
  have hsol : IsDoubleNullSolution 3 Λ S Ω r φ := by
    apply LocRi191.doubleNullSolution_of_local_models (by norm_num) hSU
    intro p hp
    rcases hp with hp | hp
    · exact ⟨E, Ω0, r0, φ0Dev, hp, hsE, hEgerm hp, hΩE, hrE, hφE⟩
    · exact ⟨Q, ΩS, rS, φS, hWQ hp, hs, hQgerm hp,
        fun q hq => (hQfields q hq).1, fun q hq => (hQfields q hq).2.1,
        fun q hq => (hQfields q hq).2.2⟩
  have hcone : initialCone R ⊆ S := by
    intro p hp
    by_cases hpv : p.2 < vStar
    · exact Or.inl ⟨hd0.2.2.2.2.1 hp, hpv⟩
    · exact Or.inr ⟨⟨by rw [hp.1], by rw [hp.1]; exact hp.2.1, hp.2.2⟩,
        by rw [hp.1]; exact hη, hv0v.trans_le (not_lt.mp hpv)⟩
  refine ⟨Ω, r, φ, hd0.1, hST, ⟨UE ∪ OW, hUE.union hOW, hSform⟩, ?_, hcone, hsol, ?_, ?_, ?_⟩
  · intro p hp q hq hqu hqv
    rcases hp with hp | hp
    · exact Or.inl ⟨hd0.2.2.2.1 p hp.1 q hq hqu hqv, hqv.trans_lt hp.2⟩
    · by_cases hqvs : q.2 < vStar
      · apply Or.inl
        refine ⟨?_, hqvs⟩
        rw [hD₀Dom]
        exact ⟨hq, hqu.trans_lt (hp.2.1.trans (hηv.trans hv0v))⟩
      · exact Or.inr ⟨hq, hqu.trans_lt hp.2.1, hv0v.trans_le (not_lt.mp hqvs)⟩
  · intro p hp
    rcases hp with hp | hp
    · rw [hrE hp]
      exact hd0.2.2.2.2.2.2.1 p hp.1
    · rw [(hQfields p (hWQ hp)).2.1]
      have hpos : 0 < rS p := lt_of_lt_of_le (by linarith : 0 < v0 / 4) (hrpos p (hWQ hp))
      refine ⟨hpos.le, ⟨fun he => (hpos.ne' he).elim, ?_⟩⟩
      intro hc
      have hc' : p.1 = p.2 := hc
      linarith [hp.2.1, hp.2.2]
  · intro p hp hc
    have hpE : p ∈ E := by
      rcases hp with hp | hp
      · exact hp
      · have hc' : p.1 = p.2 := hc
        exact False.elim (by linarith [hp.2.1, hp.2.2])
    have hV : {q : ℝ × ℝ | q.2 < vStar} ∈ 𝓝 p :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds hpE.2
    have h0E : D₀ =ᶠ[𝓝 p] E := by
      filter_upwards [hV] with q hq
      apply propext
      exact ⟨fun hqD => ⟨hqD, hq⟩, And.left⟩
    have hrg : r0 =ᶠ[𝓝[D₀] p] r := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hV,
        self_mem_nhdsWithin] with q hqV hqD
      exact (hrE ⟨hqD, hqV⟩).symm
    rw [← CextO.hawkingMass_germ_eq (h0E.trans (hEgerm hpE)) (hΩE hpE).symm hrg (hrE hpE).symm]
    exact hd0.2.2.2.2.2.2.2.1 p hpE.1 hc
  · rintro ⟨u, v⟩ ⟨hu, hvI⟩
    change u = 0 at hu
    subst u
    by_cases hvs : v < vStar
    · have hpE : (0, v) ∈ E := ⟨hd0.2.2.2.2.1 ⟨rfl, hvI⟩, hvs⟩
      obtain ⟨hrad, hdata⟩ := hd0.2.2.2.2.2.2.2.2 (0, v) ⟨rfl, hvI⟩
      refine ⟨(hrE hpE).trans hrad, (hφE hpE).trans (hdata.trans ?_)⟩
      simp [phiLam, Chi.profile_eq_zero_of_le 5 (show v / 2 ≤ vStar / 2 by linarith)]
    · have hvv0 : v0 < v := hv0v.trans_le (not_lt.mp hvs)
      have hpQ : (0, v) ∈ Q := ⟨⟨le_rfl, hη.le⟩, hvv0.le, hvI.2⟩
      obtain ⟨-, hrS, hφS⟩ := hleft v ⟨hvv0.le, hvI.2⟩
      exact ⟨((hQfields _ hpQ).2.1).trans hrS, ((hQfields _ hpQ).2.2).trans hφS⟩

end CriticalCollapse.Bpx292
