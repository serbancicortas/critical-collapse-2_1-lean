module

public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Mono.Monotone

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem

/-- The centre-normalized squared lapse in the paper v chart,
 : divide the V lapse by
the inverse outgoing chart Jacobian dv/dV = 2n|V|^(2n-1). -/
noncomputable def paperLapse (n : ℕ) (Ω2 : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Ω2 (toUV n p) / (2 * (n : ℝ) * |b0VGamma n p.2| ^ (2 * (n : ℝ) - 1))

/-- Graph node MG-APP-DATA#radius-map-data:
the two interior cone charts are inverse on the negative half-line. -/
theorem paperChart_leftInverse {n : ℕ} (hn : 4 ≤ n) {u : ℝ} (hu : u < 0) :
    b0vOfV n (b0Vchart n u) = u := by
  have hn0 : (2 * (n : ℝ)) ≠ 0 := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  unfold b0vOfV b0Vchart
  rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
    ← Real.rpow_mul (abs_nonneg u), one_div, inv_mul_cancel₀ hn0, Real.rpow_one,
    abs_of_neg hu, neg_neg]

/-- Graph node MG-APP-DATA#radius-map-data, source chart
calculus: V_Gamma has a positive classical derivative and the inverse chart
Jacobian J=2n|V_Gamma|^(2n-1) satisfies J V_Gamma'=1. -/
theorem centreChartJacobian {n : ℕ} (hn : 4 ≤ n) {u : ℝ} (hu : u < 0) :
    let J := 2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)
    0 < J ∧ HasDerivAt (b0VGamma n) (deriv (b0VGamma n) u) u ∧
      J * deriv (b0VGamma n) u = 1 := by
  intro J
  have hVG : b0VGamma n u < 0 := b0Vchart_neg hu
  have hJ : 0 < J := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hVG.ne) _)
  have hv := ((hasDerivAt_abs_neg hu).rpow_const
    (p := 1 / (2 * (n : ℝ))) (Or.inl (abs_pos.mpr hu.ne).ne')).neg
  have hd : HasDerivAt (b0VGamma n) (deriv (b0VGamma n) u) u :=
    (show DifferentiableAt ℝ (b0VGamma n) u from hv.differentiableAt).hasDerivAt
  have hi : HasDerivAt (b0vOfV n) J (b0VGamma n u) := by
    change HasDerivAt (fun y : ℝ => -(|y| ^ (2 * (n : ℝ)))) J (b0VGamma n u)
    convert ((hasDerivAt_abs_neg hVG).rpow_const
      (p := 2 * (n : ℝ)) (Or.inl (abs_pos.mpr hVG.ne).ne')).neg using 1 <;>
      (try dsimp only [b0vOfV, J]) <;> ring
  have hcomp : HasDerivAt (fun x : ℝ => x) (J * deriv (b0VGamma n) u) u := by
    apply (hi.comp u hd).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hu] with x hx
    exact (paperChart_leftInverse hn hx).symm
  exact ⟨hJ, hd, by simpa using hcomp.deriv.symm⟩


/-- Graph node MG-APP-DATA#radius-map-data: transport the selected barred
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
    ((centreChartJacobian hn hu.2).2.1.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ico uIn 0 u hu)
  have hgPos : ∀ u ∈ I, 0 < derivWithin g I u := by
    intro u hu
    rw [hgD u hu]
    obtain ⟨hJ,_,hJac⟩ := centreChartJacobian hn hu.2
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
    have hJac := centreChartJacobian hn hq.2.2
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
  have hJ := centreChartJacobian hn hp.2.2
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


end CriticalCollapse.MgEndA
