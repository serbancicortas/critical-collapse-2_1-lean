module

public import CriticalCollapse.Proofs.CovRootA.Chart
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Mono.Monotone

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem

/-- and L.386-390: transport the selected barred
solution back to its smooth paper chart. This is a calculus helper, with the
sealed solution predicate in both charts. -/
theorem paperChart_solutionAndPartialV {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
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

/-- Graph node B0-MONO, same-field bridge:
apply the landed monotonicity theorem to the full SOL predecessor through the
actual paper chart. The integral identity and both lower bounds are retained. -/
theorem b0Mono_fromSolution_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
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
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) :
    
      ∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u', p.2) * r (toUV n (u', p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
        (p.2 - p.1) / 2 ≤ r (toUV n p) := by
  obtain ⟨hPaper,hV⟩ := paperChart_solutionAndPartialV hn huIn hV0 hB0SOL.1
  apply B0.b0Mono hΛ (hPaper.2.2.2.1.of_le (by norm_num)) hPaper.2.2.2.2.2.1
    (fun p hp => (hPaper.2.2.2.2.2.2 p hp).2.1)
  · intro u hu
    exact (hB0SOL.2.2 u hu).1
  · intro u hu
    rw [hV (u,u) ⟨hu.1,le_rfl,hu.2⟩]
    exact (hB0SOL.2.2 u hu).2.2.2

end CriticalCollapse.B0ChainB
