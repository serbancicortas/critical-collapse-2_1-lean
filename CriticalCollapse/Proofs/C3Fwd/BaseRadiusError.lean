module

public import CriticalCollapse.Proofs.C3Fwd.TotalOrderStep

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 Gt36Q.Gluing Ode4

/-- P53G-CONV (P52-GAPS L260–266), initial extra radius order.
First field errors give every second radius error through the wave
equation and both Raychaudhuri equations. -/
theorem p53gConv_base_radius_error (Λ r₀ C : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ K ≥ 1, ∀ {k : ℕ} {a b T : ℝ} {Ω r φ Ω₀ s ψ : ℝ × ℝ → ℝ},
    2 ≤ k → a < b → 0 < T →
    let D := Icc a b ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ → IsDoubleNullSolution k Λ D Ω₀ s ψ →
    (∀ p ∈ D, r₀ ≤ r p) → (∀ p ∈ D, r₀ ≤ s p) →
    JetDist 1 D r (fun _ => 0) C → JetDist 1 D s (fun _ => 0) C →
    JetDist 1 D φ (fun _ => 0) C → JetDist 1 D ψ (fun _ => 0) C →
    JetDist 1 D (fun p => Real.log (Ω p)) (fun _ => 0) C →
    JetDist 1 D (fun p => Real.log (Ω₀ p)) (fun _ => 0) C →
    ∀ ρ ≥ 0, JetDist 1 D r s (C*ρ) → JetDist 1 D φ ψ (C*ρ) →
    JetDist 1 D (fun p => Real.log (Ω p)) (fun p => Real.log (Ω₀ p)) (C*ρ) →
    JetDist 2 D r s (K*ρ) := by
  obtain ⟨F,hF,hforce⟩ := p53gConv_actual_forcing_jet_difference 0 Λ r₀ C hr₀ hC
  obtain ⟨R,hR,hray⟩ := p53gConv_ray_jet_difference 0 C hC
  let K := 1+C+F+R
  have hCK : C ≤ K := by dsimp [K]; linarith
  have hFK : F ≤ K := by dsimp [K]; linarith
  have hRK : R ≤ K := by dsimp [K]; linarith
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro k a b T Ω r φ Ω₀ s ψ hk hab hT D hs ht hr hsrad br bs bp bq bl bm ρ hρ dr dp dl
  have cr : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have cs : ContDiffOn ℝ 1 s D := ht.2.2.2.1.of_le (by norm_cast; omega)
  have cp : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_cast; omega)
  have cq : ContDiffOn ℝ 1 ψ D := ht.2.2.2.2.1.of_le (by norm_cast; omega)
  have cl : ContDiffOn ℝ 1 (fun p => Real.log (Ω p)) D :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le (by norm_cast; omega)
  have cm : ContDiffOn ℝ 1 (fun p => Real.log (Ω₀ p)) D :=
    (ht.2.2.1.log (fun p hp => (ht.2.2.2.2.2.1 p hp).ne')).of_le (by norm_cast; omega)
  have hforceF := hforce hs ht (by omega) br bs bl.lower bm.lower bp bq hr hsrad
    ρ hρ dr dl.lower dp
  have hrayF := hray hs ht cr cs cl cm cp cq br bs bl bm bp bq ρ hρ dr dl dp
  have hsrc := gt20_sources hs (fun p hp => hr₀.trans_le (hr p hp))
  have href := gt20_sources ht (fun p hp => hr₀.trans_le (hsrad p hp))
  have hcl : D ⊆ closure (interior D) :=
    Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
      ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  exact p53gConv_radius_next_error hs.2.1 hcl
    (hs.2.2.2.1.of_le (by norm_cast; omega))
    (ht.2.2.2.1.of_le (by norm_cast; omega))
    (hsrc.2.2.1.of_le (by simp)) (href.2.2.1.of_le (by simp))
    hsrc.2.2.2.2.2 href.2.2.2.2.2
    (dr.mono (mul_le_mul_of_nonneg_right hCK hρ))
    (hforceF.2.2.mono (mul_le_mul_of_nonneg_right hFK hρ))
    (hrayF.1.mono (mul_le_mul_of_nonneg_right hRK hρ))
    (hrayF.2.mono (mul_le_mul_of_nonneg_right hRK hρ))

end CriticalCollapse.C3Fwd
