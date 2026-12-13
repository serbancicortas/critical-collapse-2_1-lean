module

public import CriticalCollapse.Proofs.BnChainD.LapseAlgebra
public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.Model2.BNC03

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-05#compactness: ALL
five frozen model equations pass from moving domains to the actual
classical C2 limit of the ORIGINAL lapse, radius and scalar. Log-lapse
convergence and radius C3 are conclusions of calculus/BNC-03, not
extra assumptions. Domain inclusion is only pointwise eventual. -/
theorem bnc05_moving_model_equations {Λ : ℝ} {D : ℕ → Set (ℝ × ℝ)}
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) (hacc : S ⊆ closure (interior S))
    {Ωn rn φn : ℕ → ℝ × ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : ∀ n, IsDoubleNullSolution 2 Λ (D n) (Ωn n) (rn n) (φn n))
    (hmem : ∀ p ∈ S, ∀ᶠ n in atTop, p ∈ D n)
    (hΩ : ContDiffOn ℝ 2 Ω S) (hr : ContDiffOn ℝ 2 r S) (hφ : ContDiffOn ℝ 2 φ S)
    (hpos : ∀ p ∈ S, 0 < Ω p)
    (hlΩ : ∀ p ∈ S, Tendsto (fun n => bnc05Jet (D n) (Ωn n) p) atTop (𝓝 (bnc05Jet S Ω p)))
    (hlr : ∀ p ∈ S, Tendsto (fun n => bnc05Jet (D n) (rn n) p) atTop (𝓝 (bnc05Jet S r p)))
    (hlφ : ∀ p ∈ S, Tendsto (fun n => bnc05Jet (D n) (φn n) p) atTop (𝓝 (bnc05Jet S φ p))) :
    IsDoubleNullSolution 2 Λ S Ω r φ := by
  have alg := bnc05_lapse_jet_algebra hS hΩ hr hpos
  have algn (n : ℕ) := bnc05_lapse_jet_algebra (hsol n).2.1 (hsol n).2.2.1
    ((hsol n).2.2.2.1.of_le (by norm_num)) (hsol n).2.2.2.2.2.1
  have coord {fn : ℕ → Fin 7 → ℝ} {f : Fin 7 → ℝ}
      (h : Tendsto fn atTop (𝓝 f)) (j : Fin 7) :
      Tendsto (fun n => fn n j) atTop (𝓝 (f j)) :=
    (continuous_apply j).tendsto f |>.comp h
  have eqLimit {A B : ℕ → ℝ} {a b : ℝ}
      (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
      (he : ∀ᶠ n in atTop, A n=B n) : a=b :=
    tendsto_nhds_unique hA (hB.congr' (he.mono (fun _ hn => hn.symm)))
  apply Model2.bnc03_isDoubleNullSolution_two hS hacc hΩ hr hφ hpos
  intro p hp
  have w0 := coord (hlΩ p hp) 0
  have wU := coord (hlΩ p hp) 1
  have wV := coord (hlΩ p hp) 2
  have wUV := coord (hlΩ p hp) 5
  have r0 := coord (hlr p hp) 0
  have rU := coord (hlr p hp) 1
  have rV := coord (hlr p hp) 2
  have rUU := coord (hlr p hp) 3
  have rUV := coord (hlr p hp) 5
  have rVV := coord (hlr p hp) 6
  have pU := coord (hlφ p hp) 1
  have pV := coord (hlφ p hp) 2
  have pUV := coord (hlφ p hp) 5
  simp [bnc05Jet] at w0 wU wV wUV r0 rU rV rUU rUV rVV pU pV pUV
  have hInv := w0.inv₀ (hpos p hp).ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply eqLimit ((tendsto_const_nhds.mul r0).mul pUV) ((rU.mul pV).neg.sub (rV.mul pU))
    filter_upwards [hmem p hp] with n hn
    exact ((hsol n).2.2.2.2.2.2 p hn).1
  · apply eqLimit (tendsto_const_nhds.mul rUV) ((tendsto_const_nhds.mul w0).mul r0)
    filter_upwards [hmem p hp] with n hn
    exact ((hsol n).2.2.2.2.2.2 p hn).2.1
  · rw [(alg p hp).1]
    apply eqLimit
      (tendsto_const_nhds.mul ((((hInv.neg.mul hInv).mul wU).mul wV).add (hInv.mul wUV)))
      (((tendsto_const_nhds.mul pU).mul pV).add (tendsto_const_nhds.mul w0))
    filter_upwards [hmem p hp] with n hn
    have he := ((hsol n).2.2.2.2.2.2 p hn).2.2.1
    rwa [(algn n p hn).1] at he
  · rw [(alg p hp).2.1]
    apply eqLimit ((((hInv.neg.mul hInv).mul wU).mul rU).add (hInv.mul rUU))
      (((hInv.mul r0).mul (pU.pow 2)).neg)
    filter_upwards [hmem p hp] with n hn
    have he := ((hsol n).2.2.2.2.2.2 p hn).2.2.2.1
    rwa [(algn n p hn).2.1] at he
  · rw [(alg p hp).2.2]
    apply eqLimit ((((hInv.neg.mul hInv).mul wV).mul rV).add (hInv.mul rVV))
      (((hInv.mul r0).mul (pV.pow 2)).neg)
    filter_upwards [hmem p hp] with n hn
    have he := ((hsol n).2.2.2.2.2.2 p hn).2.2.2.2
    rwa [(algn n p hn).2.2] at he

end CriticalCollapse.BnChainD
