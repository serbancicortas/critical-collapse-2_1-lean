module

public import CriticalCollapse.Proofs.RiiEps.StripFullTransport

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2

/-- Graph node RIIE2-M (L.2723–2728), closed-solution transport route.
The weighted edge data and complete zeroth-order comparison yield the full
G package before the exact Bondi conversion on the canonical radial slices.
The outgoing data coefficient is standing, before the cone and strip. -/
theorem strip_bondi_from_closed_solution (n : ℕ) (A B K L eta : ℝ)
    (hn : 4 ≤ n) (hL : L < 0) (heta : 0 < eta)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    let a := 1-1/(2*(n : ℝ))
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ M > 0,
      ∀ T Umax W : ℝ, 0 < T → T < Umax → Umax ≤ U0 → 0 < W → W ≤ 1 →
      W^(n : ℝ) ≤ K*T^((a+2)/2) →
      ∀ (aE : ℝ) (Omega2 r phi : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 L (strip (-Umax) (-T) (-W)) Omega2 r phi →
      (∀ p ∈ strip (-Umax) (-T) (-W),
        let U := |p.1|
        let t := |p.2|
        let a := 1-1/(2*(n : ℝ))
        let D := strip (-Umax) (-T) (-W)
        let d := U^(a+2)+t^(2*(n : ℝ)-1)
        let ga := gammaApprox L aE (-T) (bondiGamma D Omega2 r) p
        d/B ≤ partialV D r p ∧ partialV D r p ≤ B*d ∧
        ga/B ≤ bondiGamma D Omega2 r p ∧ bondiGamma D Omega2 r p ≤ B*ga ∧
        U^a/(B*d) ≤ ga ∧ ga ≤ B*U^a/d ∧
        U^a/B ≤ Omega2 p ∧ Omega2 p ≤ B*U^a ∧
        |r p-U/2| ≤ B*U^(a+2) ∧ |partialU D r p+1/2| ≤ B*U^(a+1)) →
      (∀ t ∈ Icc 0 W,
        |Real.sqrt (r (-T,-t))*partialV (strip (-Umax) (-T) (-W)) phi (-T,-t)| ≤
          A*(T^(a+3/2)+t^((n : ℝ)-1))) →
      (∀ U ∈ Icc T Umax,
        |Real.sqrt (r (-U,-W))*partialU (strip (-Umax) (-T) (-W)) phi (-U,-W)| ≤
          A*U^(-(1/2) : ℝ)) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (fun p => Real.log (Omega2 p)) (-T,-t)| ≤
          A*(T^(a+1)+t^((n : ℝ)-1-n/(a+2)))) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) (-T,-t)| ≤
          A*(T^(2*a+2)+t^((n : ℝ)-2)*T^(-(1/2) : ℝ))) →
      (∀ t ∈ Icc 0 W,
        let D := strip (-Umax) (-T) (-W)
        |partialV D (partialV D (fun q => Real.log (Omega2 q))) (-T,-t)| ≤
          A*(T^(2*a+2)+t^((n : ℝ)-2-n/(a+2)))) →
      (∀ t ∈ Icc 0 W,
        let D := strip (-Umax) (-T) (-W)
        |partialV D (partialV D (partialV D phi)) (-T,-t)| ≤
          A*(T^(3*a+3)+t^((n : ℝ)-3)*T^(-(1/2):ℝ)+t^((n : ℝ)-2-n/(a+2))*T^(a+1))) →
      let D := strip (-Umax) (-T) (-W)
      let inv := Function.invFunOn (bondiMap r) D
      let Phi := phi ∘ inv
      let gamma := bondiGamma D Omega2 r ∘ inv
      let bar := bondiGammabar D r ∘ inv
      let N := partialU D phi ∘ inv
      ∀ p ∈ D, let J := fixedUSlice (bondiMap r '' D) p.1
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => gamma (p.1,rho)) J (r p)| ≤
            M*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => bar (p.1,rho)) J (r p)| ≤
            M*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        |bar (p.1,r p)| ≤ M ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => Phi (p.1,rho)) J (r p)| ≤
            M*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (fun rho => N (p.1,rho)) J (r p)| ≤
            M*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
        |N (p.1,r p)| ≤ M*|p.1|^(-(1 : ℝ)) := by
  intro a
  obtain ⟨U1,hU1,hU11,C,hBC,hG⟩ := strip_g_from_closed_solution n A B K L hn hA hB hK
  have hC : 1 ≤ C := hB.trans hBC
  have hB0 : 0 < B := by linarith
  obtain ⟨U2,hU2,hU21,M,hM,hMbound⟩ := riiE2M_of_full_predecessors n hn L eta hL heta C hC
  refine ⟨min U1 U2,lt_min hU1 hU2,(min_le_left _ _).trans hU11,M,hM,?_⟩
  intro T Umax W hT hTU hU hW hW1 hwidth aE Omega2 r phi hsol hz hDT hN hDTL hDTP hDTL2 hDT3
  have hG' := hG T Umax W hT hTU (hU.trans (min_le_left _ _)) hW hW1 hwidth
    aE Omega2 r phi hsol hz hDT hN hDTL hDTP hDTL2 hDT3
  have hu : -U2 ≤ -Umax := neg_le_neg (hU.trans (min_le_right _ _))
  apply hMbound (-Umax) (-T) (-W) aE Omega2 r phi hu (neg_lt_neg hTU)
    (neg_neg_of_pos hT) (neg_le_neg hW1) (neg_neg_of_pos hW) hG'
  intro p hp
  obtain ⟨hr0,hr1,hg0,hg1,hga0,hga1,hO0,hO1,hr,hru⟩ := hz p hp
  have hUp : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hT)).ne
  let d := |p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)
  let ga := gammaApprox L aE (-T) (bondiGamma (strip (-Umax) (-T) (-W)) Omega2 r) p
  have hd : 0 < d := by dsimp only [d]; positivity
  have hga : 0 ≤ ga := le_trans (by positivity : 0 ≤ |p.1|^a/(B*d)) hga0
  exact ⟨(div_le_div_of_nonneg_left hd.le hB0 hBC).trans hr0,
    hr1.trans (mul_le_mul_of_nonneg_right hBC hd.le),
    (div_le_div_of_nonneg_left hga hB0 hBC).trans hg0,
    hg1.trans (mul_le_mul_of_nonneg_right hBC hga),
    (div_le_div_of_nonneg_left (by positivity) (mul_pos hB0 hd)
      (mul_le_mul_of_nonneg_right hBC hd.le)).trans hga0,
    hga1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (by positivity)) hd.le),
    (div_le_div_of_nonneg_left (by positivity) hB0 hBC).trans hO0,
    hO1.trans (mul_le_mul_of_nonneg_right hBC (by positivity)),
    hr.trans (mul_le_mul_of_nonneg_right hBC (by positivity)),
    hru.trans (mul_le_mul_of_nonneg_right hBC (by positivity))⟩

end CriticalCollapse.RiiEps
