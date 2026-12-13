module

public import CriticalCollapse.Proofs.Ext252.Energy
public import CriticalCollapse.Proofs.Cm232.ScalarWave
public import CriticalCollapse.Proofs.P51x289.Bootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph nodes P5IMP-DA3/P5IMP-DA4, energy application
(P51-P52-IMPROVE sections 4.1–4.2): apply the landed exterior energy
inequalities to every actual commuted scalar difference jet. The highest
mixed derivative is supplied by the two scalar PDEs, not by an additional
regularity premise. Both inequalities retain the actual commutator source
and the outgoing difference flux. This is an analytic intermediate. -/
theorem difference_energy_estimates (n k : ℕ) (hn : 4 ≤ n) (κ C_PA : ℝ)
    (hκ : 0 < κ) (hPA : 0 ≤ C_PA) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1 ∧
    ∀ (a ε T Λ : ℝ), 0 < ε → a < -ε → 0 < T → |a| ≤ U →
    ∀ (Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ),
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let I := Icc a (-ε)
    let w := Elem.b0c n^2+1
    let Φ := fun p => φδ p-φε p
    let F := Cm232.differenceForcing D rδ rε φε
    IsDoubleNullSolution k Λ D Ωδ rδ φδ →
    IsDoubleNullSolution k Λ D Ωε rε φε →
    (∀ p ∈ D, 0 < rδ p) → (∀ p ∈ D, 0 < rε p) →
    (∀ p ∈ D,
      |partialV D rδ p-(κ/2)*|p.1|^(w+1)| ≤ C_PA*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      |rδ p+p.1/2| ≤ C_PA*|p.1|^(w+1)) →
    (∀ p ∈ D, |partialU D rδ p+1/2| ≤ C_PA*|p.1|^w) →
    ∀ i ≤ k-1,
    let G := fun p => ((partialV D)^[i] F) p-Cm232.waveCommutator I D rδ Φ i p
    ∀ u ∈ I, ∀ V ∈ Icc 0 T,
    (P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤
      C*((∫ v in 0..V, (((partialV D)^[i+1] Φ) (-ε,v))^2)+
        ∫ s in u..(-ε), ∫ v in 0..V,
          |s|^(2*w+1)*(partialU D ((partialV D)^[i] Φ) (s,v))^2+|s| *(G (s,v))^2)) ∧
    (P51x289.incomingDifferenceEnergy D Φ a ε i u V ≤
      C*((∫ s in u..(-ε), |s| *(partialU D ((partialV D)^[i] Φ) (s,0))^2)+
        ∫ s in u..(-ε), ∫ v in 0..V,
          |partialU D ((partialV D)^[i] Φ) (s,v)*((partialV D)^[i+1] Φ) (s,v)|+
          |s| *|G (s,v)*partialU D ((partialV D)^[i] Φ) (s,v)|)) := by
  obtain ⟨C,U,hC,hU,hU1,henergy⟩ := Ext252.energyEstimateDvExt n hn κ C_PA hκ hPA
  refine ⟨C,U,hC,hU,hU1,?_⟩
  intro a ε T Λ hε ha hT haU Ωδ rδ φδ Ωε rε φε
  dsimp only
  intro hsδ hsε hrδ hrε hpre1 hpre4 i hi
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let I := Icc a (-ε)
  let Φ := fun p => φδ p-φε p
  let ψ := ((partialV D)^[i] Φ)
  let Hδ := Ode4.bn08PhiSource D rδ φδ
  let Hε := Ode4.bn08PhiSource D rε φε
  let A := partialU D (fun p => Real.log (rδ p))
  let B := partialV D (fun p => Real.log (rδ p))
  let G := fun p => 2*(((partialV D)^[i] Hδ) p-((partialV D)^[i] Hε) p)+
    A p*((partialV D)^[i+1] Φ) p+B p*partialU D ψ p
  have hk := hsδ.1
  have hD := hsδ.2.1
  have hΦ : ContDiffOn ℝ k Φ D := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have hψ : ContDiffOn ℝ 1 ψ D := Calc.contDiffOn_iterate_partialV hD i 1
    (hΦ.of_le (by exact_mod_cast (show 1+i ≤ k by omega)))
  have hIn : I.Nontrivial := ⟨a,⟨le_rfl,ha.le⟩,-ε,⟨ha.le,le_rfl⟩,ha.ne⟩
  have hJn : (Icc (0:ℝ) T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hsourceδ := (Bnc04b.auxiliarySources hsδ hrδ).1
  have hsourceε := (Bnc04b.auxiliarySources hsε hrε).1
  have hlog : ContDiffOn ℝ 1 (fun p => Real.log (rδ p)) D :=
    (hsδ.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))).log (fun p hp => (hrδ p hp).ne')
  have hA : ContinuousOn A D := (Calc.contDiffOn_partialU hD hlog).continuousOn
  have hB : ContinuousOn B D := (Calc.contDiffOn_partialV hD hlog).continuousOn
  have hG : ContinuousOn G D :=
    (continuousOn_const.mul
      ((Calc.contDiffOn_iterate_partialV hD i 0 (hsourceδ.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.sub
      (Calc.contDiffOn_iterate_partialV hD i 0 (hsourceε.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn)).add
      (hA.mul ((Calc.contDiffOn_iterate_partialV hD (i+1) 0
        (hΦ.of_le (by exact_mod_cast (show 0+(i+1) ≤ k by omega)))).continuousOn)) |>.add
      (hB.mul (Calc.contDiffOn_partialU hD hψ).continuousOn)
  have hnormal (j : ℕ) (hj : j ≤ k) := Cm232.normal_sub hD j
    (hsδ.2.2.2.2.1.of_le (by exact_mod_cast hj)) (hsε.2.2.2.2.1.of_le (by exact_mod_cast hj))
  have hder (p : ℝ × ℝ) (hp : p ∈ D) :
      HasDerivWithinAt (fun u => ((partialV D)^[i+1] Φ) (u,p.2))
        (((partialV D)^[i] Hδ) p-((partialV D)^[i] Hε) p) I p.1 := by
    have hd := Cm232.ScalarOnly.scalar_jet_hasDeriv ordConnected_Icc ordConnected_Icc hJn hk hD
      hsδ.2.2.2.1 hsδ.2.2.2.2.1 (fun p hp => (hsδ.2.2.2.2.2.2 p hp).1) hrδ (by omega : i+1 ≤ k) hp
    have he := Cm232.ScalarOnly.scalar_jet_hasDeriv ordConnected_Icc ordConnected_Icc hJn hsε.1 hsε.2.1
      hsε.2.2.2.1 hsε.2.2.2.2.1 (fun p hp => (hsε.2.2.2.2.2.2 p hp).1) hrε (by omega : i+1 ≤ k) hp
    apply (hd.sub he).congr
    · intro s hs
      exact hnormal (i+1) (by omega) ⟨hs,hp.2⟩
    · exact hnormal (i+1) (by omega) hp
  have hnext (p : ℝ × ℝ) : partialV D ψ p = ((partialV D)^[i+1] Φ) p := by
    rw [Function.iterate_succ_apply']
  have htop (p : ℝ × ℝ) (hp : p ∈ D) :
      derivWithin (fun u => partialV D ψ (u,p.2)) I p.1 =
        ((partialV D)^[i] Hδ) p-((partialV D)^[i] Hε) p := by
    have hh := hder p hp
    have heq : (fun u => partialV D ψ (u,p.2)) = fun u => ((partialV D)^[i+1] Φ) (u,p.2) := by
      funext u; exact hnext (u,p.2)
    rw [heq]
    exact hh.derivWithin (uniqueDiffOn_Icc ha p.1 hp.1)
  have hGeq : ∀ p ∈ D, G p = ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p-
      Cm232.waveCommutator I D rδ Φ i p := by
    intro p hp
    have he := Cm232.difference_commuted ordConnected_Icc ordConnected_Icc hIn hJn hsδ hsε hrδ hrε
      (by omega : i+1 ≤ k) hp
    have hm : Cm232.mixedV I D (i+1) Φ p = ((partialV D)^[i] Hδ) p-((partialV D)^[i] Hε) p :=
      (hder p hp).derivWithin (uniqueDiffOn_Icc ha p.1 hp.1)
    dsimp only at he
    rw [hm,Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hD
      (hΦ.of_le (by exact_mod_cast (show i+1 ≤ k by omega))) hp] at he
    obtain ⟨hU,hV⟩ := Cm232.log_coefficients hD
      (hsδ.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hrδ hp
    dsimp only [G,A,B,ψ]
    rw [hU,hV]
    exact he
  have he := henergy a (-ε) T ha (neg_neg_of_pos hε) hT haU rδ ψ G
    (hsδ.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))) hψ hG hpre1 hpre4
    (by
      intro p hp
      have hd := (hder p hp).differentiableWithinAt
      apply hd.congr
      · intro u hu; exact hnext (u,p.2)
      · exact hnext p)
    (by
      intro p hp
      rw [htop p hp,hnext])
  intro u hu V hV
  obtain ⟨hout,hin⟩ := he u hu V hV
  have hnextfun : partialV D ψ = ((partialV D)^[i+1] Φ) := funext hnext
  dsimp only [D] at hnextfun
  change (∫ y in 0..V, (partialV D ψ (u,y))^2) +
    (∫ x in u..(-ε), ∫ y in 0..V, |x|⁻¹*(partialV D ψ (x,y))^2) ≤ _ at hout
  change (∫ x in u..(-ε), |x| *(partialU D ψ (x,V))^2) ≤ _ at hin
  simp only [hnextfun] at hout hin
  have hconvert : EqOn G (fun p => ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p-
      Cm232.waveCommutator I D rδ Φ i p) D := hGeq
  have hmap : ∀ s ∈ Icc u (-ε), ∀ v ∈ Icc 0 V, (s,v) ∈ D :=
    fun s hs v hv => ⟨⟨hu.1.trans hs.1,hs.2⟩,hv.1,hv.2.trans hV.2⟩
  have hforce : ∀ s ∈ Icc u (-ε), ∀ v ∈ Icc 0 V, G (s,v) =
      ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) (s,v)-
        Cm232.waveCommutator I D rδ Φ i (s,v) := fun s hs v hv => hconvert (hmap s hs v hv)
  have hw : 2*(Elem.b0c n^2+1)+1 = 2*Elem.b0c n^2+3 := by ring
  constructor
  · convert hout using 1
    · unfold P51x289.outgoingDifferenceEnergy
      simp only [Function.iterate_succ_apply']
      rfl
    · congr 2
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu.2] at hs
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hV.1] at hv
      dsimp only
      rw [← hw,← hforce s hs v hv]
  · have hmix : P51x289.incomingDifferenceEnergy D Φ a ε i u V =
        ∫ s in u..(-ε), |s| *(partialU D ψ (s,V))^2 := by
      unfold P51x289.incomingDifferenceEnergy
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu.2] at hs
      dsimp only
      rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hD
        (hΦ.of_le (by exact_mod_cast (show i+1 ≤ k by omega))) ⟨⟨hu.1.trans hs.1,hs.2⟩,hV⟩]
    rw [hmix]
    convert hin using 1
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu.2] at hs
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hV.1] at hv
    dsimp only
    rw [← hforce s hs v hv]

end CriticalCollapse.ExtOwnerB
