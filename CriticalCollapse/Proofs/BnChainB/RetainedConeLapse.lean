module

public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set DoubleNull GammaCe

/-- Graph node BNCD-TU (BNCD-CLOSE §3.6, Data). On the shared
outgoing chart, the prescribed radius and scaled scalar determine the
whole logarithmic lapse trace from the normalized vertex. Both
derivative domains are the original solution domains. -/
theorem bncdTU_retained_cone_log_lapse {P Q : Set (ℝ × ℝ)}
    {Ω r φ Ωe re φe : ℝ × ℝ → ℝ} {Λ t b ε : ℝ} (htb : t < b)
    (hP : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hQ : IsDoubleNullSolution 3 Λ Q Ωe re φe)
    (hConeP : ∀ v ∈ Icc t b, (t,v) ∈ P)
    (hConeQ : ∀ v ∈ Icc t b, (t,v) ∈ Q)
    (hRadius : ∀ v ∈ Icc t b, re (t,v) = r (t,v))
    (hScalar : ∀ v ∈ Icc t b, φe (t,v) = (1-ε)*φ (t,v))
    (hSlope : ∀ v ∈ Icc t b, 0 < partialV P r (t,v))
    (hVertex : Ω (t,t) = 1 ∧ Ωe (t,t) = 1 ∧ partialV P r (t,t) = 1/2) :
    ∀ v ∈ Icc t b, Real.log (Ωe (t,v)) =
      ε*(2-ε)*Real.log 2 + (1-ε)^2*Real.log (Ω (t,v)/partialV P r (t,v)) +
        Real.log (partialV P r (t,v)) := by
  have hRe (v : ℝ) (hv : v ∈ Icc t b) :
      partialV Q re (t,v) = partialV P r (t,v) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data htb hConeP hConeQ
      (hP.2.2.2.1.differentiableOn (by norm_num))
      (hQ.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun x hx => by rw [one_mul]; exact hRadius x hx) hv
  have hPhie (v : ℝ) (hv : v ∈ Icc t b) :
      partialV Q φe (t,v) = (1-ε)*partialV P φ (t,v) :=
    partialV_eq_of_scaled_cone_data htb hConeP hConeQ
      (hP.2.2.2.2.1.differentiableOn (by norm_num))
      (hQ.2.2.2.2.1.differentiableOn (by norm_num)) hScalar hv
  have hSlopeE (v : ℝ) (hv : v ∈ Icc t b) : 0 < partialV Q re (t,v) :=
    (hRe v hv).symm ▸ hSlope v hv
  let f := fun v => Real.log (Ωe (t,v)/partialV Q re (t,v))
  let g := fun v => (1-ε)^2*Real.log (Ω (t,v)/partialV P r (t,v)) + ε*(2-ε)*Real.log 2
  let d := fun v => (1-ε)^2*(r (t,v)*(partialV P φ (t,v))^2/partialV P r (t,v))
  have hf (v : ℝ) (hv : v ∈ Icc t b) : HasDerivWithinAt f (d v) (Icc t b) v := by
    have h := GammaCe.solution_logGamma_derivative hQ hConeQ hSlopeE hv
    rw [hRadius v hv,hRe v hv,hPhie v hv] at h
    apply h.congr_deriv
    dsimp [d]
    ring
  have hg (v : ℝ) (hv : v ∈ Icc t b) : HasDerivWithinAt g (d v) (Icc t b) v :=
    ((GammaCe.solution_logGamma_derivative hP hConeP hSlope hv).const_mul ((1-ε)^2)).add_const _
  have hVertexEq : f t = g t := by
    dsimp [f,g]
    rw [hRe t ⟨le_rfl,htb.le⟩,hVertex.1,hVertex.2.1,hVertex.2.2]
    norm_num
    ring
  have hEq := eq_of_has_deriv_right_eq
    (fun v hv => (hf v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hv))
    (fun v hv => (hg v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hv))
    (fun v hv => (hf v hv).continuousWithinAt)
    (fun v hv => (hg v hv).continuousWithinAt) hVertexEq
  intro v hv
  have hh := hEq v hv
  dsimp [f,g] at hh
  rw [Real.log_div (hQ.2.2.2.2.2.1 _ (hConeQ v hv)).ne' (hSlopeE v hv).ne',hRe v hv] at hh
  linarith only [hh]

end CriticalCollapse.BnChainB
