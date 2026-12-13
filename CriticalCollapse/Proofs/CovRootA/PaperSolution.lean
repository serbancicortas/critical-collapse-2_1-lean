module

public import CriticalCollapse.Proofs.CovRootA.Chart
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology B0 B0x287 DoubleNull Elem

/-- Graph node COV-RESTRICT-BG ( and L.386–390): transport the selected barred
solution back to its smooth paper chart. This is a calculus helper, with the
sealed solution predicate in both charts. -/
theorem covPaperChart_solutionAndPartialV {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ) :
    IsDoubleNullSolution 3 Λ (b0D uIn) (paperLapse n Ω)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)) ∧
    ∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p =
        partialV (b0P n uIn V0) r (toUV n p) /
          (2 * (n : ℝ) * |b0VGamma n p.2| ^ (2 * (n : ℝ) - 1)) := by
  let I := Ico uIn 0
  let g := b0VGamma n
  let gi := Function.invFunOn g I
  let J := g '' I
  let E := toUV n '' b0D uIn
  have hnt : I.Nontrivial :=
    ⟨uIn,⟨le_rfl,huIn⟩,uIn / 2,⟨by linarith,by linarith⟩,by linarith⟩
  have hgC : ContDiffOn ℝ 4 g I := by
    intro u hu
    exact ((Real.contDiffAt_rpow_const_of_ne (abs_pos.mpr hu.2.ne).ne').comp u
      (contDiffAt_id.abs hu.2.ne)).neg.contDiffWithinAt
  have hgD (u : ℝ) (hu : u ∈ I) :
      derivWithin g I u = deriv g u :=
    ((CovRootA.centreChartJacobian hn hu.2).2.1.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ico uIn 0 u hu)
  have hgPos : ∀ u ∈ I, 0 < derivWithin g I u := by
    intro u hu
    rw [hgD u hu]
    obtain ⟨hJ,_,hJac⟩ := CovRootA.centreChartJacobian hn hu.2
    change 0 < deriv (b0VGamma n) u
    nlinarith
  have hg := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Ico hnt hgC (by norm_num) hgPos
  have hid : IsIncrDiffeoOn 4 (fun u : ℝ => u) (fun u : ℝ => u) I I :=
    { ordConnected := ordConnected_Ico
      ordConnected' := ordConnected_Ico
      nontrivial := hnt
      mapsTo := fun _ h => h
      mapsTo_inv := fun _ h => h
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := fun _ _ _ _ h => h }
  have hR : IsNullReparam 4 (fun u : ℝ => u) (fun u : ℝ => u)
      g gi I I I J (b0D uIn) E :=
    ⟨hid,hg,fun p hp => ⟨⟨hp.1,hp.2.1.trans_lt hp.2.2⟩,
      ⟨hp.1.trans hp.2.1,hp.2.2⟩⟩,rfl⟩
  have hE : E ⊆ b0P n uIn V0 := by
    dsimp only [E]
    rw [toUV_image_b0D (show 1 ≤ n by omega)]
    exact fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le.trans hV0.le⟩
  have hESol := Model2.isDoubleNullSolution_mono hsol hE
    (hR.uniqueDiffOn_image (by norm_num) (uniqueDiffOn_b0D huIn))
  have hΩ : ∀ q ∈ b0D uIn, Ω (q.1,g q.2) =
      paperLapse n Ω q / (derivWithin (fun u : ℝ => u) I q.1 * derivWithin g I q.2) := by
    intro q hq
    have hqI : q.2 ∈ I := ⟨hq.1.trans hq.2.1,hq.2.2⟩
    have hJac := CovRootA.centreChartJacobian hn hq.2.2
    have hJ0 := hJac.1.ne'
    have hg0 := (hgPos q.2 hqI).ne'
    have hId : derivWithin (fun u : ℝ => u) I q.1 = 1 :=
      (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Ico uIn 0 _ (hR.sub hq).1)
    rw [hId,one_mul]
    change Ω (toUV n q) =
      (Ω (toUV n q) / (2 * (n : ℝ) * |b0VGamma n q.2| ^ (2 * (n : ℝ) - 1))) /
        derivWithin g I q.2
    rw [hgD q.2 hqI]
    have heq := hJac.2.2
    rw [div_div]
    change Ω (toUV n q) = Ω (toUV n q) /
      (2 * (n : ℝ) * |b0VGamma n q.2| ^ (2 * (n : ℝ) - 1) * deriv (b0VGamma n) q.2)
    rw [heq,div_one]

  have hPaper := (isDoubleNullSolution_reparam_iff hR
    (fun _ _ => rfl) (fun _ _ => rfl) hΩ).mp hESol
  refine ⟨hPaper,?_⟩
  intro p hp
  have hpI : p.2 ∈ I := (hR.sub hp).2
  have hJ := CovRootA.centreChartJacobian hn hp.2.2
  have hd : deriv g p.2 ≠ 0 := by
    intro he
    have hh := hJ.2.2
    change _ * deriv g p.2 = 1 at hh
    rw [he,mul_zero] at hh
    exact zero_ne_one hh
  have hInv := hg.derivWithin_inv_mul (by norm_num) hpI
  rw [hgD p.2 hpI] at hInv
  have heqInv : derivWithin gi J (g p.2) =
      2 * (n : ℝ) * |b0VGamma n p.2| ^ (2 * (n : ℝ) - 1) := by
    apply mul_right_cancel₀ hd
    exact hInv.trans hJ.2.2.symm
  have hV := (partials_r_of_reparam hR (by norm_num) (uniqueDiffOn_b0D huIn)
    (hPaper.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp).2
  have hres := Model2.partialV_subset hE hESol.2.1 (hR.mem_image hp).1
    (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hE (hR.mem_image hp).1))
  rw [heqInv] at hV
  apply (eq_div_iff hJ.1.ne').mpr
  change partialV (b0D uIn) (fun q => r (toUV n q)) p * _ = _
  calc
    _ = partialV E r (p.1,g p.2) := by rw [hV]; dsimp only [g, toUV, b0VGamma]; ring
    _ = partialV (b0P n uIn V0) r (toUV n p) := hres


/-- Graph node COV-RESTRICT-BG, paper-chart
bridge: the complete SOL conclusion gives an all-orders paper solution and
its normalized centre trace. The lapse normalization follows from the mass
and radius identities; no additional centre datum is assumed. -/
theorem covPaperCentre_fromSolution_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
 :
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn)
      (paperLapse n Ω2) (fun p => r (toUV n p)) (fun p => φ (toUV n p))) ∧
    ∀ u ∈ Set.Ico uIn 0,
      r (toUV n (u,u)) = 0 ∧
      partialV (b0D uIn) (fun p => r (toUV n p)) (u,u) = 1/2 ∧
      paperLapse n Ω2 (u,u) = 1 ∧
      φ (toUV n (u,u)) = phiCenterLog (b0c n) u := by
  have hChart := covPaperChart_solutionAndPartialV hn
    (show uIn < 0 from huIn) hV0 hB0SOL.1
  refine ⟨?_,?_⟩
  · intro k hk
    exact ⟨hk,hChart.1.2.1,(hB0SOL.2.1 k).1,(hB0SOL.2.1 (k+1)).2.1,
      (hB0SOL.2.1 k).2.2,hChart.1.2.2.2.2.2⟩
  intro u hu
  let J := 2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)
  let I := Ico uIn 0
  let P := b0P n uIn V0
  let Γ := fun w => (w, b0VGamma n w)
  let d := deriv (b0VGamma n) u
  obtain ⟨hJ, hVGd, hJd⟩ := centreChartJacobian hn hu.2
  have hmaps : MapsTo Γ I P := fun w hw =>
    ⟨hw.1, hw.2, le_rfl, (b0Vchart_neg (n := n) hw.2).le.trans hV0.le⟩
  have hr : ContDiffOn ℝ 4 r P := hB0SOL.1.2.2.2.1
  have hD := hB0SOL.1.2.1
  have hp : Γ u ∈ P := hmaps hu
  have hG : HasDerivWithinAt Γ ((1 : ℝ), d) I u :=
    (hasDerivWithinAt_id u I).prodMk hVGd.hasDerivWithinAt
  have hcomp := (hr.differentiableOn (by norm_num) _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt
    u hG hmaps
  have hzero : HasDerivWithinAt (fun w => r (Γ w)) 0 I u :=
    (hasDerivWithinAt_const u I (0 : ℝ)).congr
      (fun w hw => (hB0SOL.2.2 w hw).1) (hB0SOL.2.2 u hu).1
  have hsum := (uniqueDiffOn_Ico uIn 0 u hu).eq_deriv _ hcomp hzero
  have hlin : fderivWithin ℝ r P (Γ u) (1,d) =
      partialU P r (Γ u) + d * partialV P r (Γ u) := by
    rw [show ((1 : ℝ), d) = (1,0) + d • ((0 : ℝ),1) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, partialU, partialV]
  rw [hlin] at hsum
  have htrace := hB0SOL.2.2 u hu
  have hrv : partialV P r (Γ u) = J / 2 := by
    have hh := (div_eq_iff hJ.ne').mp htrace.2.2.2
    change partialV P r (Γ u) = J / 2
    nlinarith
  have hru : partialU P r (Γ u) = -(1 / 2) := by
    rw [hrv] at hsum
    nlinarith [hJd]
  have hΩne : Ω2 (Γ u) ≠ 0 := (hB0SOL.1.2.2.2.2.2.1 _ hp).ne'
  have hm := htrace.2.1
  change hawkingMass Λ P Ω2 r (Γ u) = 0 at hm
  unfold hawkingMass at hm
  rw [hru, hrv, htrace.1] at hm
  field_simp [hΩne] at hm
  have hΩJ : Ω2 (Γ u) = J := by nlinarith
  refine ⟨htrace.1,?_,?_,htrace.2.2.1⟩
  · rw [hChart.2 (u,u) ⟨hu.1,le_rfl,hu.2⟩]
    exact htrace.2.2.2
  · change Ω2 (Γ u) / J = 1
    rw [hΩJ,div_self hJ.ne']

end CriticalCollapse.CovRootA
