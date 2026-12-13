module

public import CriticalCollapse.Proofs.RrChainC.FirstStripActualAnomalySeam
public import CriticalCollapse.Proofs.RrChainC.SeamNormalizedThirdJump
public import CriticalCollapse.Proofs.P66ExtA.SourceSlices

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Elem NCData GammaCe Rrx294 Ri211 RrChainB

/-- RR-64-B2-SEAM (RR-64-B-C23 §5.5(ii)). On source-normalized
transverse fibres through the seam, the actual H-Gamma datum yields the
three exact signed jumps. The lapse jump is independent of the incoming
parameter. The common physical derivatives come from the C3 solution
on the original outgoing chart. -/
theorem rr64b2Seam_actualFibreJumps {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧
      ∀ uRR eRR : ℝ, uRR ≤ U → eRR ≤ 1/16 →
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) 0, ∀ eps ∈ Ioo (0:ℝ) (min eRR (eps1 uIn)),
      ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        let a := uEps eps
        let b := epsilonSeam c Λ eps
        let m := 1/(2*(1-(cEps c eps)^2))
        let Q := fun v : ℝ => -|v|^(1/(2*m))
        let v := outgoingPowerInverse m
        let H := fun z => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,z))
        let E := fun t => if Q a < t then H (v t) else H (v (Q a))
        let F := renormalizedV E (Q b)
        let σ := Q a
        let δ := (2*m*(-σ)^(2*m-1))^2*(eps*(2-eps)*|Λ|/2)
        ∀ (T : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
          IsDoubleNullSolution 3 Λ T Ω r φ →
          ∀ (A : ℝ) (S : Set ℝ), A < σ →
          (∀ u ∈ S, ∀ W ∈ Icc A (Q b), (u,W) ∈ T) →
          let Jl := Icc A σ
          let Jr := Icc σ (Q b)
          let Kl := Icc (F A) (F σ)
          let Kr := Icc (F σ) (F (Q b))
          let g := Real.exp (-E σ)
          let L := fun u V => Real.log (Ω (u,V))
          let Ll := fun u => (L u - (fun _ => E σ)) ∘ Function.invFunOn F Jl
          let Lr := fun u => (L u - E) ∘ Function.invFunOn F Jr
          let jump := fun u => iteratedDerivWithin 2 (Lr u) Kr (F σ) -
              iteratedDerivWithin 2 (Ll u) Kl (F σ)
          let third := fun (f : ℝ × ℝ → ℝ) u =>
            iteratedDerivWithin 3 ((fun V => f (u,V)) ∘ Function.invFunOn F Jr) Kr (F σ) -
            iteratedDerivWithin 3 ((fun V => f (u,V)) ∘ Function.invFunOn F Jl) Kl (F σ)
          (∀ u ∈ S, jump u = -g^2*δ ∧
            third r u = -g^3*δ*partialV T r (u,σ) ∧
            Real.sqrt (r (u,σ))*third φ u = -g^3*δ*Real.sqrt (r (u,σ))*partialV T φ (u,σ)) ∧
          ∀ u ∈ S, derivWithin jump S u = 0 := by
  obtain ⟨U,hU,hU₁,H⟩ := rr64b2Seam_actualAnomalyJets hn hΛ
  refine ⟨U,hU,hU₁,?_⟩
  intro uRR eRR hu he c hc uIn huIn eps heps D hD hC a b m Q v H₀ E F σ δ T Ω r φ hSol A S hA hFib Jl Jr Kl Kr g L Ll Lr jump third
  obtain ⟨hσb,_,hE,_,hE₁,hE₂,_⟩ := H uRR eRR hu he c hc uIn huIn eps heps D hD hC
  let I := Icc A (Q b)
  have hI := uniqueDiffOn_Icc (hA.trans hσb)
  have hσ : σ ∈ I := ⟨hA.le,hσb.le⟩
  have hEq : (fun V => if σ < V then E V else E σ) = E := by
    funext V
    by_cases hV : σ < V
    · exact ite_eq_left hV
    · change ¬Q a < V at hV
      change (if Q a < V then E V else E (Q a)) =
        (if Q a < V then H₀ (v V) else H₀ (v (Q a)))
      rw [ite_eq_right hV,ite_eq_right hV]
      change (if Q a < Q a then H₀ (v (Q a)) else H₀ (v (Q a))) = _
      rw [ite_self]
  have hR := hSol.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hL : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) T :=
    hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hrule (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f T) (u : ℝ) (hu : u ∈ S) :
      third f u = -g^3*δ*partialV T f (u,σ) := by
    have hSlice := hf.comp (contDiffOn_const.prodMk contDiffOn_id) (hFib u hu)
    have h := rr64b2Seam_normalizedThirdJump hA hσb (hE.of_le (by norm_num)) hE₁ hSlice
    dsimp only at h
    rw [hEq] at h
    have hs := P66ExtA.sourceSlice_partialV_jets hSol.2.1 hI (hFib u hu) hf
      1 (by norm_num) σ hσ
    simp only [iteratedDerivWithin_one,Function.iterate_one] at hs
    change third f u = -Real.exp (-3*E σ)*iteratedDerivWithin 2 E (Icc σ (Q b)) σ*
      derivWithin (fun V => f (u,V)) I σ at h
    rw [hs,hE₂] at h
    rw [h]
    change -Real.exp (-3*E σ)*δ*partialV T f (u,σ) = _
    rw [show -3*E σ = -E σ+-E σ+-E σ by ring,Real.exp_add,Real.exp_add]
    dsimp only [g]
    ring
  have hJ : ∀ u ∈ S, jump u = -g^2*δ := by
    intro u hu
    have hSlice := hL.comp (contDiffOn_const.prodMk contDiffOn_id) (hFib u hu)
    have h := rr64b2Seam_normalizedSecondLapseJump hA hσb (hE.of_le (by norm_num)) hE₁
      (hSlice.of_le (by norm_num))
    dsimp only at h
    rw [hEq,hE₂] at h
    change jump u = _ at h
    rw [h]
    change -Real.exp (-2*E σ)*δ = _
    rw [show -2*E σ = -E σ+-E σ by ring,Real.exp_add]
    dsimp only [g]
    ring
  refine ⟨?_,?_⟩
  · intro u hu
    refine ⟨hJ u hu,hrule r hR u hu,?_⟩
    rw [hrule φ hSol.2.2.2.2.1 u hu]
    ring
  · intro u hu
    rw [derivWithin_congr hJ (hJ u hu)]
    change derivWithin (Function.const ℝ (-g^2*δ)) S u = 0
    simp only [derivWithin_const,Pi.zero_apply]

end CriticalCollapse.RrChainC
