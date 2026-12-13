module

public import CriticalCollapse.Proofs.RrChainC.StripA3PastRestriction
public import CriticalCollapse.Proofs.RrChainC.StripPastScalarRegularity

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.7–2.10): the A3
bootstrap improves at every point of a backward-past test set in the ambient source domain.
The stronger bound retains the M-independent incoming coefficient and
any preassigned A4 remainder tolerance. Scalar regularity belongs to the ambient solution; local
dissipation follows from H1/H2. No test-set derivative is used. This is the
local bootstrap step, before source-data and continuation assembly. -/
theorem strip2B_A3BootstrapTestSet {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K C C0 CI CO M1 M2 M3 R : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (hΛ : Λ ≤ 0)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 < M3) (hR : 0 < R) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let z := rho-eta
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    let L := C0+(|Λ| *C/4)*C0/rho
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ {T uIn W b : ℝ},
      0 < T → -U0 ≤ uIn → 0 < W → 0 ≤ b → W ≤ K*T^rho →
      ∀ {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {gEnd : ℝ → ℝ},
        let ψ := stripPsi (-T) (-W) φ
        let f := partialU D ψ
        let g := partialV D ψ
        let gamma := fun p => Ω p/partialV D r p
        let ga := stripGammaA Λ b (-T) gEnd
        let e := fun p => Real.log (gamma p/ga p)
        IsDoubleNullSolution 2 Λ D Ω r φ → S ⊆ D → S ⊆ strip2 uIn (-T) (-W) →
        (∀ p ∈ S, Icc p.1 (-T) ×ˢ Icc (-W) p.2 ⊆ S) →
        ContDiffOn ℝ 1 ψ D →
        (∀ p ∈ S, 0 < partialV D r p) →
        (∀ v ∈ Icc (-W) 0, 0 < gEnd v) →
        (∀ v, (-T,v) ∈ S → gamma (-T,v) = gEnd v) →
        (∀ s, (s,-W) ∈ S → |partialU D φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)) →
        (∀ v, (-T,v) ∈ S → |partialV D φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
        (∀ p ∈ S, gamma p ≤ C*|p.1|^(-2 : ℝ) ∧ ga p ≤ C*|p.1|^(-2 : ℝ) ∧
          |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧ |Ω p| ≤ C*|p.1|^a ∧
          |e p| ≤ 1 ∧ |e p| ≤ M3*|p.1|^z) →
        (∀ s, (s,-W) ∈ S → |e (s,-W)| ≤ C0*|s|^rho) →
        (∀ p ∈ S,
          ((∫ t in -W..p.2, g (p.1,t)^2) +
            (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ M1*|p.1|^d1) ∧
          ((∫ s in p.1..-T, |s|^a*f (s,p.2)^2) ≤ M2*|p.1|^d2)) →
        ∀ p ∈ S, |e p| ≤ L*|p.1|^rho+R*|p.1|^z ∧ |e p| ≤ (M3/2)*|p.1|^z := by
  intro x a q rho z d1 d2 L
  let delta := min R (M3/4)
  have hd : 0 < delta := lt_min hR (by positivity)
  obtain ⟨U3,hU3,hU31,H⟩ := strip2B_A3PastRestriction (M3 := M3) hn heta heta1 hΛ hK hC hC0 hCI hCO
    hM1 hM2 hd
  obtain ⟨UL,hUL,hUL1,HL⟩ := strip2B_sumPowerCutoff
    (fun _ : Fin 1 => L) (fun _ => rho) (z := z) (show 0 < M3/4 by positivity)
    (fun _ => by dsimp [z]; linarith)
  refine ⟨min U3 UL,lt_min hU3 hUL,(min_le_left _ _).trans hU31,?_⟩
  intro T uIn W b hT huIn hW hb hwidth D S Ω r φ gEnd ψ f g gamma ga e
    hsol hSD hS hpast hψ hrV hGp hdata hN hOut hsource hdatum hboot p hp
  have ht := neg_neg_of_pos hT
  obtain ⟨hpu,hpT,hpV⟩ := hS hp
  have hneg := hpT.trans_lt ht
  have hu : T ≤ -p.1 := by simpa only [neg_neg] using neg_le_neg hpT
  have hU : -p.1 ≤ min U3 UL := by linarith
  have hN' (s : ℝ) (hs : s ∈ Icc p.1 (-T)) : (s,-W) ∈ S :=
    hpast p hp ⟨hs,⟨le_rfl,hpV.1⟩⟩
  have hOut' (v : ℝ) (hv : v ∈ Icc (-W) p.2) : (-T,v) ∈ S :=
    hpast p hp ⟨⟨hpT,le_rfl⟩,hv⟩
  have hA (t : ℝ) (ht : t ∈ Icc (-W) p.2) :
      (∫ s in p.1..-T, |s|^a*f (s,t)^2) ≤ M2*|p.1|^d2 :=
    (hboot (p.1,t) (hpast p hp ⟨⟨le_rfl,hpT⟩,ht⟩)).2
  have hD : (∫ s in p.1..-T, ∫ t in -W..p.2, |s|⁻¹ * g (s,t)^2) ≤ M1*|p.1|^d1 :=
    (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hpV.1
      (fun t _ => sq_nonneg (g (p.1,t))))).trans (hboot p hp).1
  have hh := H (U := -p.1) hT hu (hU.trans (min_le_left _ _)) hW hpV hb hwidth
    (D := D) hsol
    (by
      intro q hq
      exact hSD (hpast p hp (by simpa only [neg_neg] using hq))) hψ
    (fun q hq => hrV q (hpast p hp (by simpa only [neg_neg] using hq)))
    (fun v hv => hGp v ⟨hv.1,hv.2.trans hpV.2⟩)
    (fun v hv => hdata v (hOut' v hv))
    (by simpa only [neg_neg,abs_of_neg hneg] using hA)
    (by simpa only [neg_neg,abs_of_neg hneg,Real.rpow_neg_one] using hD)
    (by simpa only [neg_neg] using fun s hs => hN s (hN' s hs))
    (fun t ht => hOut t (hOut' t ht))
    (by simpa only [neg_neg] using fun q hq => hsource q (hpast p hp hq))
    (by simpa only [neg_neg] using fun s hs => hdatum s (hN' s hs))
  change |e (-( -p.1),p.2)| ≤ L*(-p.1)^rho+delta*(-p.1)^z at hh
  have hh' : |e p| ≤ L*|p.1|^rho+delta*|p.1|^z := by
    simpa only [neg_neg,abs_of_neg hneg] using hh
  have hlead := HL |p.1| ⟨abs_nonneg _,by simpa only [abs_of_neg hneg] using hU.trans (min_le_right _ _)⟩
    (abs_pos.mpr hneg.ne)
  have hlead' : L*|p.1|^rho ≤ (M3/4)*|p.1|^z := by
    simpa only [Fin.sum_univ_one] using hlead
  have hdelta : delta*|p.1|^z ≤ (M3/4)*|p.1|^z :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hdeltaR : delta*|p.1|^z ≤ R*|p.1|^z :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨hh'.trans (add_le_add le_rfl hdeltaR),hh'.trans (by linarith only [hlead',hdelta])⟩

end CriticalCollapse.RrChainC
