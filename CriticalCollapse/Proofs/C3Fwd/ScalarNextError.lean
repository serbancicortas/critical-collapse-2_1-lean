module

public import CriticalCollapse.Proofs.C3Fwd.ScalarPureErrorStep
public import CriticalCollapse.Proofs.C3Fwd.JetErrorClosure
public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 GtCore148 GGGou2 Gt36Q.Gluing Ode4

/-- Graph node P53G-CONV, full scalar induction step
(P52-GAPS L261–266): all NEXT scalar coordinate jets inherit the common
error rate from the previous scalar/radius/forcing errors and the known
normal error. The pure-u part is proved from the actual wave hierarchy,
and every other word follows from the actual mixed equation. -/
theorem p53gConv_scalar_next_error (n : ℕ) (r₀ C : ℝ)
    (hn : 1 ≤ n) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∀ (k : ℕ) (Λ a b T : ℝ), a < b → 0 < T → T ≤ 1 → n+1 ≤ k →
    ∀ Ω r φ Ω₀ s ψ : ℝ × ℝ → ℝ,
    let D := Icc a b ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ → IsDoubleNullSolution k Λ D Ω₀ s ψ →
    (∀ p ∈ D, r₀ ≤ r p) → (∀ p ∈ D, r₀ ≤ s p) →
    (∀ u ∈ Icc a b, φ (u,0)=ψ (u,0)) →
    JetDist (n+1) D r (fun _ => 0) C → JetDist (n+1) D s (fun _ => 0) C →
    JetDist n D φ (fun _ => 0) C → JetDist (n+1) D ψ (fun _ => 0) C →
    JetDist n D (bn08PhiSource D s ψ) (fun _ => 0) C →
    ∀ ρ ∈ Icc 0 1,
    JetDist (n+1) D r s (C*ρ) → JetDist n D φ ψ (C*ρ) →
    JetDist (n-1) D (bn08PhiSource D r φ) (bn08PhiSource D s ψ) (C*ρ) →
    (∀ p ∈ D, |((partialV D)^[n+1] φ) p-((partialV D)^[n+1] ψ) p| ≤ C*ρ) →
    JetDist (n+1) D φ ψ (K*ρ) := by
  obtain ⟨M,hM,hpure⟩ := p53gConv_scalar_pure_error_step n r₀ C hn hr₀ hC
  let K := C+M*Real.exp M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCK : C ≤ K := by
    dsimp only [K]
    exact le_add_of_nonneg_right (mul_nonneg hM (Real.exp_pos M).le)
  refine ⟨K,hK,?_⟩
  intro k Λ a b T hab hT hT1 hnk Ω r φ Ω₀ s ψ D hs ht hrad hsrad hedge br bs bp bq bF ρ hρ dr dp dF hnormal
  have hD := hs.2.1
  have hcl : D ⊆ closure (interior D) :=
    Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
      ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have cp : ContDiffOn ℝ (n+1:ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cq : ContDiffOn ℝ (n+1:ℕ) ψ D := ht.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have hpos : ∀ p ∈ D, 0 < r p := fun p hp => hr₀.trans_le (hrad p hp)
  have hspos : ∀ p ∈ D, 0 < s p := fun p hp => hr₀.trans_le (hsrad p hp)
  have hsrc := gt20_sources hs hpos
  have href := gt20_sources ht hspos
  have cF : ContDiffOn ℝ (n-1:ℕ) (bn08PhiSource D r φ) D := hsrc.1.of_le
    (by exact_mod_cast (show n-1 ≤ k-1 by omega))
  have cG : ContDiffOn ℝ (n-1:ℕ) (bn08PhiSource D s ψ) D := href.1.of_le
    (by exact_mod_cast (show n-1 ≤ k-1 by omega))
  have hbase := p53gConv_mixed_difference_equation hD
    (cp.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega)))
    (cq.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega)))
    hsrc.2.2.2.1 href.2.2.2.1
  have hCρ : C*ρ ≤ K*ρ := mul_le_mul_of_nonneg_right hCK hρ.1
  apply p53gConv_next_jet_error hD hcl cp cq (dp.mono hCρ)
  · intro w hw hu hv p hp
    have hreg : ContDiffOn ℝ (n-1+2:ℕ) (fun p => φ p-ψ p) D :=
      (cp.sub cq).of_le (by norm_cast; omega)
    have hh := p53gConv_mixed_word_bound hD hcl hreg hbase
      (jetDist_sub hD cF cG dF) w (by omega) hu hv hp
    rw [p53gConv_word_sub hD w (cp.of_le (by exact_mod_cast hw))
      (cq.of_le (by exact_mod_cast hw)) hp] at hh
    exact hh.trans hCρ
  · intro p hp
    have hh := hpure k Λ a b T hab hT hnk Ω r φ Ω₀ s ψ hs ht hrad hsrad
      hedge br bs bp bq bF ρ hρ dr dp dF p hp
    have hmT : M*T ≤ M := by nlinarith only [mul_le_mul_of_nonneg_left hT1 hM]
    have hexp := Real.exp_le_exp.mpr hmT
    have hcoef : M*T*Real.exp (M*T) ≤ K :=
      (mul_le_mul hmT hexp (Real.exp_pos _).le hM).trans
        (by dsimp [K]; linarith)
    exact ⟨hh.trans (mul_le_mul_of_nonneg_right hcoef hρ.1),(hnormal p hp).trans hCρ⟩

end CriticalCollapse.C3Fwd
