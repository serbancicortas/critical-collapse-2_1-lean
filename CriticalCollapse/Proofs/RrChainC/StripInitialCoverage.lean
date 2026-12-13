module

public import CriticalCollapse.Proofs.Rm267.RootM

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Geom LocRi191 Gcc258

/-- STRIP2-CLOSE §2.10, initial-domain comparison. Restrict a mixed
development to a smaller outgoing cutoff, preserving centre derivatives
and the prescribed data. The restricted fields are the original fields. -/
def strip2B_restrictMixed {k : ℕ} {Λ uIn uEnd Xb X : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hb : uEnd < Xb) (hX : Xb ≤ X)
    (d : BackwardDevelopment k Λ (kM uIn uEnd X) (dataM uIn uEnd X) centerLine a Ωd rd φd) :
    BackwardDevelopment k Λ (kM uIn uEnd Xb) (dataM uIn uEnd Xb) centerLine a Ωd rd φd := by
  let K := kM uIn uEnd Xb
  let D := d.domain ∩ K
  have hsub : K ⊆ kM uIn uEnd X := fun _ hp =>
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩
  have hdata : dataM uIn uEnd Xb ⊆ dataM uIn uEnd X := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · exact Or.inr ⟨hp.1,hp.2.1,hp.2.2.trans hX⟩
  have hdataK : dataM uIn uEnd Xb ⊆ K := by
    rintro p (⟨he,hlo,hhi⟩ | ⟨he,hlo,hhi⟩)
    · exact ⟨hlo,hhi,he.le,he ▸ hhi.trans hb.le⟩
    · exact ⟨he.symm ▸ hu.le,he.le,he.symm ▸ hlo,hhi⟩
  have hOpen : ∃ O, IsOpen O ∧ D = O ∩ K := by
    obtain ⟨O,hO,hD⟩ := d.relativeOpen
    refine ⟨O,hO,?_⟩
    dsimp only [D]
    rw [hD,inter_assoc,inter_eq_right.mpr hsub]
  have hDiff : UniqueDiffOn ℝ D := by
    obtain ⟨O,hO,hD⟩ := hOpen
    rw [hD,inter_comm]
    exact (gtContU_uniqueDiff_kM hu hb).inter hO
  have hDD : D ⊆ d.domain := inter_subset_left
  refine
    { domain := D
      lapse := d.lapse
      radius := d.radius
      scalar := d.scalar
      sub := inter_subset_right
      relativeOpen := hOpen
      past := ⟨inter_subset_right,fun p hp q hq hpq =>
        ⟨d.past.2 p hp.1 q (hsub hq) hpq,hq⟩⟩
      contains := fun _ hp => ⟨d.contains (hdata hp),hdataK hp⟩
      solution := Model2.isDoubleNullSolution_mono d.solution hDD hDiff
      data := ⟨d.data.1.mono hdata,d.data.2.1.mono hdata,d.data.2.2.mono hdata⟩
      positive := fun p hp => d.positive p hp.1
      centre := ?_ }
  rintro p ⟨hp,hc⟩
  obtain ⟨hr,hv,hΩ,hφ⟩ := d.centre p ⟨hp.1,hc⟩
  have hder := Model2.partialV_subset hDD hDiff hp
    (d.solution.2.2.2.1.differentiableOn (by norm_cast) p hp.1)
  exact ⟨hr,hder.trans hv,hΩ,hφ⟩

/-- STRIP2-CLOSE §2.10, closed initial-domain coverage. A solution of the
same data on the closed region below the seam is included in the maximal
mixed development. The fields and the first radius and scalar partials
agree on the closed region, including its upper outgoing edge. The
compact off-centre subset supplies the radius and lapse bounds for
GT-CONT-M; their constants may depend on this particular cone. -/
theorem strip2B_initialCoverage {k : ℕ} {Λ uIn uEnd Xb X η : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hb : uEnd < Xb) (hX : Xb ≤ X)
    (hdata : MixedData k Λ uIn uEnd X η a XL Ω r φ)
    (d : BackwardDevelopment k Λ (kM uIn uEnd X) (dataM uIn uEnd X) centerLine a
      (fun p => Real.exp (mixedDatum uEnd a XL p).2.1)
      (fun p => (mixedDatum uEnd a XL p).1) (fun p => (mixedDatum uEnd a XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d)
    (e : BackwardDevelopment k Λ (kM uIn uEnd Xb) (dataM uIn uEnd Xb) centerLine a
      (fun p => Real.exp (mixedDatum uEnd a XL p).2.1)
      (fun p => (mixedDatum uEnd a XL p).1) (fun p => (mixedDatum uEnd a XL p).2.2))
    (he : e.domain = kM uIn uEnd Xb) :
    e.domain ⊆ d.domain ∧ EqOn d.lapse e.lapse e.domain ∧
      EqOn d.radius e.radius e.domain ∧ EqOn d.scalar e.scalar e.domain ∧
      EqOn (partialU d.domain d.radius) (partialU e.domain e.radius) e.domain ∧
      EqOn (partialV d.domain d.radius) (partialV e.domain e.radius) e.domain ∧
      EqOn (partialU d.domain d.scalar) (partialU e.domain e.scalar) e.domain ∧
      EqOn (partialV d.domain d.scalar) (partialV e.domain e.scalar) e.domain := by
  let d' := strip2B_restrictMixed hdata.u_lt hb hX d
  obtain ⟨hΩ,hr,hφ⟩ := gtContU_mixed_overlap hΛ d' e
  have hmem {p : ℝ × ℝ} (hd : p ∈ d.domain) (hp : p ∈ e.domain) :
      p ∈ d'.domain ∩ e.domain := ⟨⟨hd,he ▸ hp⟩,hp⟩
  obtain ⟨aN,haN,_,hCover⟩ := Rm267.gtContM hΛ hdata d hmax
  let δ := mixedCentreWidth Λ uIn uEnd η a / 4
  have hδ : 0 < δ := div_pos (gtContC_centreWidth hdata.eta_pos).1 (by norm_num)
  let P := e.domain
  let Q := P ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
  have hPc : IsCompact P := by
    change IsCompact e.domain
    rw [he]
    exact isCompact_kM uIn uEnd Xb
  have hQc : IsCompact Q :=
    hPc.inter_right (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  have hP : IsBPast (kM uIn uEnd X) P := by
    refine ⟨fun p hp => ?_,fun p hp q hq hbqp => ?_⟩
    · obtain ⟨h1,h2,h3,h4⟩ := e.sub hp
      exact ⟨h1,h2,h3,h4.trans hX⟩
    · change q ∈ e.domain
      rw [he]
      exact ⟨hq.1,hq.2.1,hq.2.2.1,hbqp.2.trans (e.sub hp).2.2.2⟩
  have hQmem {p : ℝ × ℝ}
      (hp : p ∈ (d.domain ∩ P) \ mixedCollar uIn uEnd X δ (aN/2)) : p ∈ Q := by
    refine ⟨hp.1.2,?_⟩
    change δ ≤ p.2-p.1
    exact le_of_not_gt fun hh => hp.2 ⟨d.sub hp.1.1,Or.inl hh⟩
  have hPQ : P ⊆ d.domain := by
    by_cases hnonempty : Q.Nonempty
    · have hQpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < p.2-p.1 := hδ.trans_le hp.2
      have hratio : ContinuousOn (fun p => e.radius p/(p.2-p.1)) Q :=
        (e.solution.2.2.2.1.continuousOn.mono inter_subset_left).div
          (continuous_snd.sub continuous_fst).continuousOn (fun p hp => (hQpos p hp).ne')
      obtain ⟨p,hp,hmin⟩ := hQc.exists_isMinOn hnonempty hratio
      obtain ⟨q,hq,hlim⟩ := hQc.exists_isMaxOn hnonempty
        (e.solution.2.2.1.continuousOn.mono inter_subset_left)
      have hpR : 0 < e.radius p := e.positive p hp.1 (by
        intro hc
        change p.1 = p.2 at hc
        linarith only [hQpos p hp,hc])
      refine hCover P _ (e.lapse q) hPc hP (div_pos hpR (hQpos p hp)) ?_
      intro z hz
      have hzQ := hQmem hz
      have hmatch := hmem hz.1.1 hz.1.2
      exact ⟨by
        rw [show d.radius z = e.radius z from hr hmatch]
        exact (le_div_iff₀ (hQpos z hzQ)).mp (hmin hzQ),
        (show d.lapse z = e.lapse z from hΩ hmatch) ▸ hlim hzQ⟩
    · refine hCover P 1 1 hPc hP zero_lt_one ?_
      intro z hz
      exact (hnonempty ⟨z,hQmem hz⟩).elim
  have hR : EqOn d.radius e.radius e.domain := fun _ hp => hr (hmem (hPQ hp) hp)
  have hS : EqOn d.scalar e.scalar e.domain := fun _ hp => hφ (hmem (hPQ hp) hp)
  have hDiffR : DifferentiableOn ℝ d.radius d.domain :=
    d.solution.2.2.2.1.differentiableOn (by norm_cast)
  have hDiffS : DifferentiableOn ℝ d.scalar d.domain :=
    d.solution.2.2.2.2.1.differentiableOn (by
      have hk := d.solution.1
      exact_mod_cast (show k ≠ 0 by omega))
  have hU {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g e.domain)
      (hf : DifferentiableOn ℝ f d.domain) :
      EqOn (partialU d.domain f) (partialU e.domain g) e.domain := by
    intro p hp
    rw [← Model2.partialU_subset hPQ e.solution.2.1 hp (hf p (hPQ hp))]
    exact DoubleNull.partialU_congr hfg hp
  have hV {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g e.domain)
      (hf : DifferentiableOn ℝ f d.domain) :
      EqOn (partialV d.domain f) (partialV e.domain g) e.domain := by
    intro p hp
    rw [← Model2.partialV_subset hPQ e.solution.2.1 hp (hf p (hPQ hp))]
    exact DoubleNull.partialV_congr hfg hp
  exact ⟨hPQ,fun _ hp => hΩ (hmem (hPQ hp) hp),hR,hS,
    hU hR hDiffR,hV hR hDiffR,hU hS hDiffS,hV hS hDiffS⟩

end CriticalCollapse.RrChainC
