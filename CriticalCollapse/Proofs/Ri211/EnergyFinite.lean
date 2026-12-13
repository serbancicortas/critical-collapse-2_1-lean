module

public import CriticalCollapse.Proofs.LocRi191.Integrated
public import CriticalCollapse.Proofs.LocRi191.RadiusBounds

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/--: the two centre-based null fluxes of the scalar
error f, with a=partialU f and b=partialV f, in the amended source order. -/
noncomputable def energy (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ t in p.1..p.2, (partialV D f (p.1,t))^2) +
    ∫ s in p.1..p.2, (partialU D f (s,p.2))^2

/-- Graph node RIA-ES: on each compact centre triangle,
the normalized source energy has a finite upper bound. This proves finiteness
without any energy bootstrap hypothesis or global differentiability premise. -/
theorem riaEs_finite {D : Set (ℝ × ℝ)} {u v Λ c δ : ℝ} (huv : u < v) (hv : v < 0)
    (hδ : 0 ≤ δ) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hΛ : Λ ≤ 0)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : centreTriangle u v ⊆ D) :
    ∃ M > 0, ∀ q ∈ centreTriangle u v, q.1 < q.2 →
      0 ≤ energy D (fun p => φ p-phi c p) q/(r q*|q.1|^δ) ∧
      energy D (fun p => φ p-phi c p) q/(r q*|q.1|^δ) ≤ M := by
  let f := fun p => φ p-phi c p
  let T := centreTriangle u v
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have ha := (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn
  have hb := (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn
  have hF : ContinuousOn (fun p => (partialU D f p)^2+(partialV D f p)^2) T :=
    ((ha.pow 2).add (hb.pow 2)).mono hsub
  obtain ⟨p₀,hp₀,hmax⟩ := (riaIe_triangle_compact u v).exists_isMaxOn
    ⟨(u,u),le_rfl,le_rfl,huv.le⟩ hF
  let S := (partialU D f p₀)^2+(partialV D f p₀)^2+1
  have hS : 0 < S := by dsimp [S]; positivity
  have hbound : ∀ p ∈ T, (partialU D f p)^2 ≤ S ∧ (partialV D f p)^2 ≤ S := by
    intro p hp
    have hh : (partialU D f p)^2+(partialV D f p)^2 ≤
        (partialU D f p₀)^2+(partialV D f p₀)^2 := hmax hp
    dsimp [S]
    constructor <;> nlinarith only [hh,sq_nonneg (partialU D f p),sq_nonneg (partialV D f p)]
  have hV : 0 < |v|^δ := Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _
  refine ⟨4*S/|v|^δ,div_pos (by positivity) hV,?_⟩
  intro q hq hlt
  have hQ : centreTriangle q.1 q.2 ⊆ T := fun p hp =>
    ⟨hq.1.trans hp.1,hp.2.1,hp.2.2.trans hq.2.2⟩
  have hz := riaIe_source_centre huv hs hdata hD0 hsub
  have hcQ : ∀ t ∈ Icc q.1 q.2, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2) := by
    intro t ht
    have hh := hz t ⟨hq.1.trans ht.1,ht.2.trans hq.2.2⟩
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  have hrad := (improveA3_radius_monotonicity hs hΛ hlt (hQ.trans hsub)
    (fun p hp => (hdata.1 p (hsub (hQ hp))).1) hcQ).2.2
  have hrq : 0 < r q := by linarith only [hrad,hlt]
  have hqneg : q.1 < 0 := (hq.2.1.trans hq.2.2).trans_lt hv
  have hweight : |v|^δ ≤ |q.1|^δ := Real.rpow_le_rpow (abs_nonneg _) (by
    rw [abs_of_neg hv,abs_of_neg hqneg]
    linarith only [hq.2.1,hq.2.2]) hδ
  have hw : 0 < r q*|q.1|^δ := mul_pos hrq (Real.rpow_pos_of_pos (abs_pos.mpr hqneg.ne) _)
  have hsegU : ∀ s ∈ Icc q.1 q.2, (s,q.2) ∈ T :=
    fun s ht => hQ ⟨ht.1,ht.2,le_rfl⟩
  have hsegV : ∀ t ∈ Icc q.1 q.2, (q.1,t) ∈ T :=
    fun t ht => hQ ⟨le_rfl,ht.1,ht.2⟩
  have hia : IntervalIntegrable (fun s => (partialU D f (s,q.2))^2) volume q.1 q.2 :=
    (((ha.pow 2).comp (by fun_prop) (fun s ht => hsub (hsegU s ht)))).intervalIntegrable_of_Icc hlt.le
  have hib : IntervalIntegrable (fun t => (partialV D f (q.1,t))^2) volume q.1 q.2 :=
    (((hb.pow 2).comp (by fun_prop) (fun t ht => hsub (hsegV t ht)))).intervalIntegrable_of_Icc hlt.le
  have hEa := intervalIntegral.integral_mono_on hlt.le hia intervalIntegrable_const
    (fun s ht => (hbound _ (hsegU s ht)).1)
  have hEb := intervalIntegral.integral_mono_on hlt.le hib intervalIntegrable_const
    (fun t ht => (hbound _ (hsegV t ht)).2)
  rw [intervalIntegral.integral_const] at hEa hEb
  simp only [smul_eq_mul] at hEa hEb
  have hEn : 0 ≤ energy D f q := add_nonneg
    (intervalIntegral.integral_nonneg hlt.le (fun _ _ => sq_nonneg _))
    (intervalIntegral.integral_nonneg hlt.le (fun _ _ => sq_nonneg _))
  have hE : energy D f q ≤ 4*S*r q := by
    dsimp [energy]
    nlinarith only [hEa,hEb,mul_le_mul_of_nonneg_right hrad hS.le]
  refine ⟨div_nonneg hEn hw.le,(div_le_iff₀ hw).2 ?_⟩
  have hm := mul_le_mul_of_nonneg_left hweight (show 0 ≤ (4*S/|v|^δ)*r q by positivity)
  have he : (4*S/|v|^δ)*r q*|v|^δ = 4*S*r q := by field_simp
  rw [he] at hm
  nlinarith only [hE,hm]

end CriticalCollapse.Ri211
