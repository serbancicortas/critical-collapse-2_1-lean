module

public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set DoubleNull BnChainB

/-- RR-F1-CH (RR-F1-DOWNSTREAM §3.2, L2). For each of the first
three outgoing derivatives, subtracting the same outgoing lapse
profile at both incoming endpoints leaves the commuted wave integral
unchanged. The integral uses the wave source, which has the two
outgoing derivatives needed at classical solution order three. -/
theorem rrF1Ch_lapseAnomalyTransport {Λ u a lo hi V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {H : ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hua : u ≤ a) (hlohi : lo < hi)
    (hBox : Icc u a ×ˢ Icc lo hi ⊆ D)
    (hH : ContDiffOn ℝ 3 H (Icc lo hi)) (hV : V ∈ Icc lo hi)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3) :
    let J := Icc lo hi
    let L := fun p => Real.log (Ω p)
    let Q := fun p => (Λ/2)*Ω p - partialU D φ p*partialV D φ p
    ((partialV D)^[k] L) (u,V) - iteratedDerivWithin k H J V =
      iteratedDerivWithin k (fun w => L (a,w)-H w) J V +
        ∫ t in a..u, ((partialV D)^[k-1] Q) (t,V) := by
  intro J L Q
  have hD := hSol.2.1
  have hφ := hSol.2.2.2.2.1
  have hL : ContDiffOn ℝ 3 L D :=
    hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hQ : ContDiffOn ℝ 2 Q D :=
    (contDiffOn_const.mul (hSol.2.2.1.of_le (by norm_num))).sub
      ((Calc.contDiffOn_partialU hD hφ).mul (Calc.contDiffOn_partialV hD hφ))
  have hWave : EqOn (partialU D (partialV D L)) Q D := by
    intro p hp
    have hEq := (hSol.2.2.2.2.2.2 p hp).2.2.1
    dsimp only [L,Q]
    linarith only [hEq]
  have hTransport := bncdTU_commuted_integrals hD hua hlohi hBox hL hQ hWave k hk₁ hk₃ V hV
  have haJ (w : ℝ) (hw : w ∈ J) : (a,w) ∈ D := hBox ⟨⟨hua,le_rfl⟩,hw⟩
  have hLk : ContDiffOn ℝ k L D := hL.of_le (by exact_mod_cast hk₃)
  have hSlice : ContDiffOn ℝ k (fun w => L (a,w)) J :=
    hLk.comp (contDiffOn_const.prodMk contDiffOn_id) haJ
  have hHk : ContDiffOn ℝ k H J := hH.of_le (by exact_mod_cast hk₃)
  rw [show (fun w => L (a,w)-H w) = (fun w => L (a,w))-H from rfl,
    iteratedDerivWithin_sub hV (uniqueDiffOn_Icc hlohi) (hSlice V hV) (hHk V hV),
    bncdTU_slice_jet hD (uniqueDiffOn_Icc hlohi) a haJ k hLk V hV,
    intervalIntegral.integral_symm u a]
  linarith only [hTransport]

end CriticalCollapse.RrChainC
