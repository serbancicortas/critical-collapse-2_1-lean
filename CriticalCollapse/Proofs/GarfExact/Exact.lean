module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.GarfExact

open Set CriticalCollapse.DoubleNull
open scoped ContDiff

/-- Source GARF-CLOSE L146 and arXiv v1 L.1052: the closed centre side of the negative quadrant. -/
def D0 : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ p.2 < 0}

/-- Source GARF-CLOSE L148: the positive square root of minus the first null coordinate. -/
noncomputable def a (p : ℝ × ℝ) : ℝ := Real.sqrt (-p.1)

/-- Source GARF-CLOSE L148: the positive square root of minus the second null coordinate. -/
noncomputable def b (p : ℝ × ℝ) : ℝ := Real.sqrt (-p.2)

/-- Source GARF-CLOSE L148: the positive base of the lapse power. -/
noncomputable def base (p : ℝ × ℝ) : ℝ := (a p + b p)^2 / (4 * a p * b p)

/-- Source arXiv v1 L.1056-1057, GARF-CLOSE L149: the affine Garfinkle radius. -/
noncomputable def radius (p : ℝ × ℝ) : ℝ := (p.2 - p.1) / 2

/-- Source GARF-CLOSE L149 (equivalent source scalar formula L1012-L1013). -/
noncomputable def phi (c : ℝ) (p : ℝ × ℝ) : ℝ := -2 * c * Real.log ((a p + b p) / 2)

/-- Source GARF-CLOSE L150: the logarithmic squared lapse. -/
noncomputable def logLapse (c : ℝ) (p : ℝ × ℝ) : ℝ := 2 * c^2 * Real.log (base p)

/-- Source GARF-CLOSE L150: Q=exp(L), with its positive-base power formula proved below. -/
noncomputable def lapse (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (logLapse c p)

/-- Source GARF-CLOSE L150 and node GARF-EXACT: positive square root of Q. -/
noncomputable def omega (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt (lapse c p)

/-- Source GARF-CLOSE L153-L156: gamma=2Q in the centre normalized gauge. -/
noncomputable def gamma (c : ℝ) (p : ℝ × ℝ) : ℝ := 2 * lapse c p

/-- Graph node GARF-EXACT (GARF-CLOSE L152): both square roots are positive on D0. -/
theorem garfExact_roots {p : ℝ × ℝ} (hp : p ∈ D0) :
    0 < a p ∧ 0 < b p ∧ (a p)^2 = -p.1 ∧ (b p)^2 = -p.2 := by
  have hu : 0 < -p.1 := by have := hp.1; have := hp.2; linarith
  have hv : 0 < -p.2 := neg_pos.mpr hp.2
  exact ⟨Real.sqrt_pos.2 hu, Real.sqrt_pos.2 hv,
    Real.sq_sqrt hu.le, Real.sq_sqrt hv.le⟩

/-- Graph node GARF-EXACT (GARF-CLOSE L152): the lapse base is positive. -/
theorem garfExact_base_pos {p : ℝ × ℝ} (hp : p ∈ D0) : 0 < base p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  unfold base
  positivity

/-- Graph node GARF-EXACT (GARF-CLOSE L150): Q equals the stated real power. -/
theorem garfExact_lapse_power (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    lapse c p = (base p) ^ (2 * c^2) := by
  rw [Real.rpow_def_of_pos (garfExact_base_pos hp)]
  unfold lapse logLapse
  congr 1
  ring

/-- Graph node GARF-EXACT (GARF-CLOSE L162): Q and Omega are positive. -/
theorem garfExact_lapse_pos (c : ℝ) (p : ℝ × ℝ) :
    0 < lapse c p ∧ 0 < omega c p :=
  ⟨Real.exp_pos _, Real.sqrt_pos.2 (Real.exp_pos _)⟩

/-- Graph node GARF-EXACT (GARF-CLOSE L162): radius is nonnegative and positive off Gamma. -/
theorem garfExact_radius_sign {p : ℝ × ℝ} (hp : p ∈ D0) :
    0 ≤ radius p ∧ (0 < radius p ↔ p.1 < p.2) ∧ (radius p = 0 ↔ p.1 = p.2) := by
  dsimp [radius]
  have := hp.1
  constructor
  · linarith
  constructor <;> constructor <;> intro h <;> linarith

/-- Graph node GARF-EXACT (GARF-CLOSE L158-L161): D0 has unique within-domain derivatives. -/
theorem garfExact_uniqueDiff : UniqueDiffOn ℝ D0 := by
  have hc : Convex ℝ D0 := by
    intro x hx y hy s t hs ht hst
    constructor
    · change s * x.1 + t * y.1 ≤ s * x.2 + t * y.2
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hx.1),
        mul_nonneg ht (sub_nonneg.mpr hy.1)]
    · change s * x.2 + t * y.2 < 0
      have hh : s * x.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hx.2.le
      have hh' : t * y.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hy.2.le
      by_cases h : 0 < s
      · nlinarith [mul_neg_of_pos_of_neg h hx.2]
      · have : 0 < t := by linarith
        nlinarith [mul_neg_of_pos_of_neg this hy.2]
  apply uniqueDiffOn_convex hc
  have ho : IsOpen {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 < 0} :=
    (isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  refine ⟨(-2, -1), mem_interior_iff_mem_nhds.2 ?_⟩
  exact Filter.mem_of_superset (ho.mem_nhds (by norm_num)) (fun p hp => ⟨hp.1.le, hp.2⟩)

/-- Graph node GARF-EXACT (GARF-CLOSE L158-L161): all explicit fields are smooth on D0. -/
theorem garfExact_smooth (c : ℝ) :
    ContDiffOn ℝ ∞ radius D0 ∧ ContDiffOn ℝ ∞ (phi c) D0 := by
  constructor
  · unfold radius
    fun_prop
  · intro p hp
    obtain ⟨ha, hb, hau, hbv⟩ := garfExact_roots hp
    have hA : ContDiffAt ℝ ∞ a p := by
      apply ContDiffAt.sqrt (by fun_prop)
      have := hp.1; have := hp.2
      dsimp
      linarith
    have hB : ContDiffAt ℝ ∞ b p := by
      apply ContDiffAt.sqrt (by fun_prop)
      exact ne_of_gt (neg_pos.mpr hp.2)
    have hh : (a p + b p) / 2 ≠ 0 := by positivity
    exact (contDiffAt_const.mul (((hA.add hB).div_const 2).log hh)).contDiffWithinAt

/-- Two coefficients of the ordinary derivative, used only as a computed local certificate.
Source GARF-CLOSE L164-L182; restriction to D0 is taken in `Jet.partials`. -/
def Jet (f : ℝ × ℝ → ℝ) (u v : ℝ) (p : ℝ × ℝ) : Prop :=
  HasFDerivAt f (u • ContinuousLinearMap.fst ℝ ℝ ℝ +
    v • ContinuousLinearMap.snd ℝ ℝ ℝ) p

namespace Jet

variable {f g : ℝ × ℝ → ℝ} {u v u' v' : ℝ} {p : ℝ × ℝ}

/-- Graph node GARF-EXACT (GARF-CLOSE L160-L166): computed ambient derivatives restrict to D0. -/
theorem partials (hf : Jet f u v p) (hp : p ∈ D0) :
    partialU D0 f p = u ∧ partialV D0 f p = v := by
  constructor
  · simpa using partialU_eq_of_hasFDerivWithinAt hf.hasFDerivWithinAt (garfExact_uniqueDiff p hp)
  · simpa using partialV_eq_of_hasFDerivWithinAt hf.hasFDerivWithinAt (garfExact_uniqueDiff p hp)

/-- Graph node GARF-EXACT (GARF-CLOSE L168): derivative of a constant. -/
theorem const (k : ℝ) (p : ℝ × ℝ) : Jet (fun _ => k) 0 0 p := by
  simpa [Jet] using (hasFDerivAt_const k p)

/-- Graph node GARF-EXACT (GARF-CLOSE L168): first coordinate derivative. -/
theorem fst (p : ℝ × ℝ) : Jet Prod.fst 1 0 p := by
  simpa [Jet] using (hasFDerivAt_fst (𝕜 := ℝ) (p := p))

/-- Graph node GARF-EXACT (GARF-CLOSE L168): second coordinate derivative. -/
theorem snd (p : ℝ × ℝ) : Jet Prod.snd 0 1 p := by
  simpa [Jet] using (hasFDerivAt_snd (𝕜 := ℝ) (p := p))

/-- Graph node GARF-EXACT (GARF-CLOSE L168): sum rule for derivative certificates. -/
theorem add (hf : Jet f u v p) (hg : Jet g u' v' p) :
    Jet (fun q => f q + g q) (u + u') (v + v') p := by
  unfold Jet at *
  convert HasFDerivAt.add hf hg using 1
  ext <;> simp [add_smul]

/-- Graph node GARF-EXACT (GARF-CLOSE L168): scalar multiplication rule. -/
theorem scale (k : ℝ) (hf : Jet f u v p) :
    Jet (fun q => k * f q) (k*u) (k*v) p := by
  unfold Jet at *
  convert HasFDerivAt.const_mul hf k using 1
  ext <;> simp [smul_add, smul_smul]

/-- Graph node GARF-EXACT (GARF-CLOSE L168): difference rule. -/
theorem sub (hf : Jet f u v p) (hg : Jet g u' v' p) :
    Jet (fun q => f q - g q) (u - u') (v - v') p := by
  unfold Jet at *
  convert HasFDerivAt.sub hf hg using 1
  ext <;> simp

/-- Graph node GARF-EXACT (GARF-CLOSE L168): product rule. -/
theorem mul (hf : Jet f u v p) (hg : Jet g u' v' p) :
    Jet (fun q => f q * g q) (u*g p + f p*u') (v*g p + f p*v') p := by
  unfold Jet at *
  convert HasFDerivAt.mul hf hg using 1
  ext <;> simp <;> ring

/-- Graph node GARF-EXACT (GARF-CLOSE L168): quotient rule. -/
theorem div (hf : Jet f u v p) (hg : Jet g u' v' p) (hne : g p ≠ 0) :
    Jet (fun q => f q / g q) ((u*g p - f p*u')/(g p)^2)
      ((v*g p - f p*v')/(g p)^2) p := by
  unfold Jet at *
  have hi := (hasDerivAt_inv hne).comp_hasFDerivAt p hg
  convert HasFDerivAt.mul hf hi using 1 <;> ext <;> simp <;> field_simp <;> ring

/-- Graph node GARF-EXACT (GARF-CLOSE L168): natural power rule. -/
theorem pow (hf : Jet f u v p) (n : ℕ) :
    Jet (fun q => f q ^ n) (n * f p ^ (n-1)*u) (n * f p ^ (n-1)*v) p := by
  unfold Jet at *
  convert HasFDerivAt.pow hf n using 1
  ext <;> simp

/-- Graph node GARF-EXACT (GARF-CLOSE L168): logarithm rule at nonzero arguments. -/
theorem log (hf : Jet f u v p) (hne : f p ≠ 0) :
    Jet (fun q => Real.log (f q)) (u / f p) (v / f p) p := by
  unfold Jet at *
  convert HasFDerivAt.log hf hne using 1
  ext <;> simp <;> ring

/-- Graph node GARF-EXACT (GARF-CLOSE L168): exponential rule. -/
theorem exp (hf : Jet f u v p) :
    Jet (fun q => Real.exp (f q)) (Real.exp (f p)*u) (Real.exp (f p)*v) p := by
  unfold Jet at *
  convert HasFDerivAt.exp hf using 1
  ext <;> simp

/-- Graph node GARF-EXACT (GARF-CLOSE L166): square-root rule away from zero. -/
theorem sqrt (hf : Jet f u v p) (hne : f p ≠ 0) :
    Jet (fun q => Real.sqrt (f q)) (u/(2*Real.sqrt (f p)))
      (v/(2*Real.sqrt (f p))) p := by
  unfold Jet at *
  convert HasFDerivAt.sqrt hf hne using 1
  ext <;> simp <;> ring

end Jet

/-- Graph node GARF-EXACT (GARF-CLOSE L166): first square-root derivative. -/
theorem garfExact_a_jet {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet a (-1 / (2*a p)) 0 p := by
  have hn : -p.1 ≠ 0 := by have := hp.1; have := hp.2; linarith
  have h := ((Jet.fst p).scale (-1)).sqrt (by simpa using hn)
  unfold a
  simpa only [neg_one_mul, mul_one, mul_zero, zero_div] using h

/-- Graph node GARF-EXACT (GARF-CLOSE L166): second square-root derivative. -/
theorem garfExact_b_jet {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet b 0 (-1 / (2*b p)) p := by
  have hn : -p.2 ≠ 0 := ne_of_gt (neg_pos.mpr hp.2)
  have h := ((Jet.snd p).scale (-1)).sqrt (by simpa using hn)
  unfold b
  simpa only [neg_one_mul, mul_one, mul_zero, zero_div] using h

/-- Graph node GARF-EXACT (GARF-CLOSE L171): both radius derivatives. -/
theorem garfExact_radius_jet (p : ℝ × ℝ) : Jet radius (-(1/2)) (1/2) p := by
  have h := ((Jet.snd p).sub (Jet.fst p)).scale (1/2)
  change Jet (fun q => (q.2-q.1)/2) (-(1/2)) (1/2) p
  convert h using 1 <;> simp [div_eq_mul_inv, mul_comm]

/-- Source GARF-CLOSE L172: explicit first u derivative of phi. -/
noncomputable def phiU (c : ℝ) (p : ℝ × ℝ) : ℝ := c/(a p*(a p+b p))
/-- Source GARF-CLOSE L173: explicit first v derivative of phi. -/
noncomputable def phiV (c : ℝ) (p : ℝ × ℝ) : ℝ := c/(b p*(a p+b p))
/-- Source GARF-CLOSE L178: explicit first u derivative of log Q. -/
noncomputable def logU (c : ℝ) (p : ℝ × ℝ) : ℝ := -c^2*(a p-b p)/((a p)^2*(a p+b p))
/-- Source GARF-CLOSE L179: explicit first v derivative of log Q. -/
noncomputable def logV (c : ℝ) (p : ℝ × ℝ) : ℝ := c^2*(a p-b p)/((b p)^2*(a p+b p))

/-- Graph node GARF-EXACT (GARF-CLOSE L172-L173): computed first scalar derivatives. -/
theorem garfExact_phi_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (phi c) (phiU c p) (phiV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hs := ((garfExact_a_jet hp).add (garfExact_b_jet hp)).scale (1/2)
  have hn : (1/2 : ℝ) * (a p + b p) ≠ 0 := by positivity
  have h := (hs.log hn).scale (-2*c)
  convert h using 1
  · funext q
    simp [phi, div_eq_mul_inv, mul_comm]
  all_goals
    try dsimp only [phiU, phiV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L178-L179): computed first logarithmic lapse derivatives. -/
theorem garfExact_log_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (logLapse c) (logU c p) (logV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hd : 4*a p*b p ≠ 0 := by positivity
  have hbase := ((hA.add hB).pow 2).div ((hA.scale 4).mul hB) hd
  have h := (hbase.log (garfExact_base_pos hp).ne').scale (2*c^2)
  convert h using 1
  · funext q
    rfl
  all_goals
    try dsimp only [logLapse, base, logU, logV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L182): computed squared lapse derivatives. -/
theorem garfExact_lapse_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (lapse c) (lapse c p * logU c p) (lapse c p * logV c p) p :=
  (garfExact_log_jet c hp).exp

/-- Graph node GARF-EXACT (GARF-CLOSE L158-L161): Q, its logarithm, and Omega are smooth on D0. -/
theorem garfExact_lapse_smooth (c : ℝ) :
    ContDiffOn ℝ ∞ (logLapse c) D0 ∧ ContDiffOn ℝ ∞ (lapse c) D0 ∧
      ContDiffOn ℝ ∞ (omega c) D0 := by
  have hL : ContDiffOn ℝ ∞ (logLapse c) D0 := by
    intro p hp
    obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
    have hA : ContDiffAt ℝ ∞ a p := by
      apply ContDiffAt.sqrt (by fun_prop)
      have := hp.1; have := hp.2
      dsimp
      linarith
    have hB : ContDiffAt ℝ ∞ b p := by
      apply ContDiffAt.sqrt (by fun_prop)
      exact ne_of_gt (neg_pos.mpr hp.2)
    have hd : 4*a p*b p ≠ 0 := by positivity
    have hbase : ContDiffAt ℝ ∞ base p :=
      ((hA.add hB).pow 2).div ((contDiffAt_const.mul hA).mul hB) hd
    exact (contDiffAt_const.mul (hbase.log (garfExact_base_pos hp).ne')).contDiffWithinAt
  have hQ : ContDiffOn ℝ ∞ (lapse c) D0 := hL.exp
  exact ⟨hL, hQ, hQ.sqrt (fun p _ => (garfExact_lapse_pos c p).1.ne')⟩

/-- Source GARF-CLOSE L174: the explicit mixed scalar derivative. -/
noncomputable def phiUV (c : ℝ) (p : ℝ × ℝ) : ℝ := c/(2*a p*b p*(a p+b p)^2)
/-- Source GARF-CLOSE L175: the explicit second v scalar derivative. -/
noncomputable def phiVV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c*(a p+2*b p)/(2*(b p)^3*(a p+b p)^2)
/-- Source GARF-CLOSE L180: the explicit mixed logarithmic lapse derivative. -/
noncomputable def logUV (c : ℝ) (p : ℝ × ℝ) : ℝ := -c^2/(a p*b p*(a p+b p)^2)
/-- Source GARF-CLOSE L181: the explicit second v logarithmic lapse derivative. -/
noncomputable def logVV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c^2*((a p)^2+a p*b p-(b p)^2)/((b p)^4*(a p+b p)^2)

/-- Graph node GARF-EXACT (GARF-CLOSE L174-L175): differentiate the explicit first v scalar jet. -/
theorem garfExact_phiV_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (phiV c) (phiUV c p) (phiVV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hn : b p*(a p+b p) ≠ 0 := by positivity
  have h := (Jet.const c p).div (hB.mul (hA.add hB)) hn
  convert h using 1
  · funext q
    rfl
  all_goals
    try dsimp only [phiV, phiUV, phiVV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L180-L181): differentiate the explicit first v lapse jet. -/
theorem garfExact_logV_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (logV c) (logUV c p) (logVV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hn : (b p)^2*(a p+b p) ≠ 0 := by positivity
  have h := ((hA.sub hB).scale (c^2)).div ((hB.pow 2).mul (hA.add hB)) hn
  convert h using 1
  · funext q
    rfl
  all_goals
    try dsimp only [logV, logUV, logVV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L171-L182): first derivatives with the frozen within-domain operators. -/
theorem garfExact_first (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 radius p = -(1/2) ∧ partialV D0 radius p = 1/2 ∧
    partialU D0 (phi c) p = phiU c p ∧ partialV D0 (phi c) p = phiV c p ∧
    partialU D0 (logLapse c) p = logU c p ∧ partialV D0 (logLapse c) p = logV c p ∧
    partialU D0 (lapse c) p = lapse c p * logU c p ∧
    partialV D0 (lapse c) p = lapse c p * logV c p := by
  have hr := (garfExact_radius_jet p).partials hp
  have hf := (garfExact_phi_jet c hp).partials hp
  have hL := (garfExact_log_jet c hp).partials hp
  have hQ := (garfExact_lapse_jet c hp).partials hp
  exact ⟨hr.1, hr.2, hf.1, hf.2, hL.1, hL.2, hQ.1, hQ.2⟩

/-- Graph node GARF-EXACT (GARF-CLOSE L174-L181): second within-domain v and mixed derivatives. -/
theorem garfExact_second (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 (partialV D0 (phi c)) p = phiUV c p ∧
    partialV D0 (partialV D0 (phi c)) p = phiVV c p ∧
    partialU D0 (partialV D0 (logLapse c)) p = logUV c p ∧
    partialV D0 (partialV D0 (logLapse c)) p = logVV c p := by
  have hphi : EqOn (partialV D0 (phi c)) (phiV c) D0 :=
    fun q hq => ((garfExact_phi_jet c hq).partials hq).2
  have hlog : EqOn (partialV D0 (logLapse c)) (logV c) D0 :=
    fun q hq => ((garfExact_log_jet c hq).partials hq).2
  rw [partialU_congr hphi hp, partialV_congr hphi hp,
    partialU_congr hlog hp, partialV_congr hlog hp]
  exact ⟨((garfExact_phiV_jet c hp).partials hp).1,
    ((garfExact_phiV_jet c hp).partials hp).2,
    ((garfExact_logV_jet c hp).partials hp).1,
    ((garfExact_logV_jet c hp).partials hp).2⟩

/-- Graph node GARF-EXACT (GARF-CLOSE L149): the affine radius in square-root coordinates. -/
theorem garfExact_radius_ab {p : ℝ × ℝ} (hp : p ∈ D0) :
    radius p = ((a p)^2-(b p)^2)/2 := by
  obtain ⟨-, -, hu, hv⟩ := garfExact_roots hp
  rw [hu, hv]
  unfold radius
  ring

/-- Graph node GARF-EXACT (GARF-CLOSE L171): the mixed radius derivative vanishes, also on Gamma. -/
theorem garfExact_radius_mixed {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 (partialV D0 radius) p = 0 := by
  have he : EqOn (partialV D0 radius) (fun _ => (1/2 : ℝ)) D0 :=
    fun q hq => ((garfExact_radius_jet q).partials hq).2
  rw [partialU_congr he hp]
  exact ((Jet.const (1/2) p).partials hp).1

/-- Graph node GARF-EXACT (GARF-CLOSE L195-L201): both nontrivial wave identities. -/
theorem garfExact_waves (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    2*radius p*partialU D0 (partialV D0 (phi c)) p =
      -(partialU D0 radius p*partialV D0 (phi c) p) -
        partialV D0 radius p*partialU D0 (phi c) p ∧
    partialU D0 (partialV D0 (fun q => Real.log (lapse c q))) p =
      -partialU D0 (phi c) p*partialV D0 (phi c) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hr := (garfExact_radius_jet p).partials hp
  have hf := (garfExact_phi_jet c hp).partials hp
  have hs := garfExact_second c hp
  have he : (fun q => Real.log (lapse c q)) = logLapse c := by
    funext q
    simp [lapse]
  rw [hr.1, hr.2, hf.1, hf.2, hs.1, he, hs.2.2.1, garfExact_radius_ab hp]
  constructor
  · dsimp [phiU, phiV, phiUV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring
  · dsimp [phiU, phiV, logUV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']

/-- Graph node GARF-EXACT (GARF-CLOSE L203-L223): both original Raychaudhuri equations on D0. -/
theorem garfExact_raychaudhuri (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 (fun q => (lapse c q)⁻¹*partialU D0 radius q) p =
      -((lapse c p)⁻¹*radius p*(partialU D0 (phi c) p)^2) ∧
    partialV D0 (fun q => (lapse c q)⁻¹*partialV D0 radius q) p =
      -((lapse c p)⁻¹*radius p*(partialV D0 (phi c) p)^2) := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hQ := garfExact_lapse_jet c hp
  have hn := (garfExact_lapse_pos c p).1.ne'
  have hU : EqOn (fun q => (lapse c q)⁻¹*partialU D0 radius q)
      (fun q => (-(1/2 : ℝ))/lapse c q) D0 := by
    intro q hq
    dsimp only
    rw [((garfExact_radius_jet q).partials hq).1]
    ring
  have hV : EqOn (fun q => (lapse c q)⁻¹*partialV D0 radius q)
      (fun q => (1/2 : ℝ)/lapse c q) D0 := by
    intro q hq
    dsimp only
    rw [((garfExact_radius_jet q).partials hq).2]
    ring
  rw [partialU_congr hU hp, partialV_congr hV hp,
    (((Jet.const (-(1/2)) p).div hQ hn).partials hp).1,
    (((Jet.const (1/2) p).div hQ hn).partials hp).2,
    ((garfExact_phi_jet c hp).partials hp).1,
    ((garfExact_phi_jet c hp).partials hp).2, garfExact_radius_ab hp]
  constructor <;> dsimp [logU, logV, phiU, phiV] <;>
    field_simp [hn, ha.ne', hb.ne', (add_pos ha hb).ne'] <;> ring

/-- Graph node GARF-EXACT (GARF-CLOSE L190-L234): the explicit triple is a solution of all
five frozen equations at Lambda=0, for every allowed regularity order k. -/
theorem garfExact_solution (c : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    IsDoubleNullSolution k 0 D0 (lapse c) radius (phi c) := by
  refine ⟨hk, garfExact_uniqueDiff, (garfExact_lapse_smooth c).2.1.of_le (by simp),
    (garfExact_smooth c).1.of_le (by simp), (garfExact_smooth c).2.of_le (by simp),
    fun p _ => (garfExact_lapse_pos c p).1, ?_⟩
  intro p hp
  have hw := garfExact_waves c hp
  have hr := garfExact_radius_mixed hp
  have hR := garfExact_raychaudhuri c hp
  refine ⟨hw.1, ?_, ?_, hR.1, hR.2⟩
  · simp [hr]
  · simp only [zero_mul, add_zero]
    rw [hw.2]
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L225-L234): every stated first-order centre value,
including both separate null derivatives of the squared lapse. -/
theorem garfExact_centre (c u : ℝ) (hu : u < 0) :
    radius (u,u) = 0 ∧ partialU D0 radius (u,u) = -(1/2) ∧
    partialV D0 radius (u,u) = 1/2 ∧ phi c (u,u) = -c*Real.log (-u) ∧
    partialU D0 (phi c) (u,u) = -c/(2*u) ∧
    partialV D0 (phi c) (u,u) = -c/(2*u) ∧ lapse c (u,u) = 1 ∧
    omega c (u,u) = 1 ∧ partialU D0 (lapse c) (u,u) = 0 ∧
    partialV D0 (lapse c) (u,u) = 0 := by
  have hp : (u,u) ∈ D0 := ⟨le_rfl, hu⟩
  obtain ⟨ha, hb, hs, -⟩ := garfExact_roots hp
  have hab : b (u,u) = a (u,u) := rfl
  have hbase : base (u,u) = 1 := by
    unfold base
    rw [hab]
    field_simp
    ring
  have hQ : lapse c (u,u) = 1 := by simp [lapse, logLapse, hbase]
  have hf : phi c (u,u) = -c*Real.log (-u) := by
    unfold phi
    rw [hab, show (a (u,u)+a (u,u))/2 = a (u,u) by ring]
    dsimp [a]
    rw [Real.log_sqrt (by linarith)]
    ring
  have hU : phiU c (u,u) = -c/(2*u) := by
    unfold phiU
    rw [hab]
    calc
      c/(a (u,u)*(a (u,u)+a (u,u))) = c/(2*(a (u,u))^2) := by congr 1; ring
      _ = -c/(2*u) := by rw [hs]; dsimp; ring
  have hV : phiV c (u,u) = -c/(2*u) := by
    simpa only [phiV, hab, phiU] using hU
  have hL1 : logU c (u,u) = 0 := by simp [logU, hab]
  have hL2 : logV c (u,u) = 0 := by simp [logV, hab]
  have hr := (garfExact_radius_jet (u,u)).partials hp
  have hphi := (garfExact_phi_jet c hp).partials hp
  have hQQ := (garfExact_lapse_jet c hp).partials hp
  refine ⟨by simp [radius], hr.1, hr.2, hf, hphi.1.trans hU, hphi.2.trans hV,
    hQ, ?_, ?_, ?_⟩
  · simp [omega, hQ]
  · rw [hQQ.1, hL1, mul_zero]
  · rw [hQQ.2, hL2, mul_zero]

/-- Graph node GARF-EXACT (GARF-CLOSE L153-L156): gamma is the source quotient Q/r_v. -/
theorem garfExact_gamma (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    gamma c p = lapse c p / partialV D0 radius p := by
  rw [((garfExact_radius_jet p).partials hp).2]
  unfold gamma
  ring

/-- Source GARF-CLOSE L255: the symmetric second u scalar jet. -/
noncomputable def phiUU (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c*(2*a p+b p)/(2*(a p)^3*(a p+b p)^2)
/-- Source GARF-CLOSE L176 and L258: the mixed uuv scalar jet. -/
noncomputable def phiUUV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c*(3*a p+b p)/(4*(a p)^3*b p*(a p+b p)^3)
/-- Source GARF-CLOSE L176: the mixed uvv scalar jet. -/
noncomputable def phiUVV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c*(a p+3*b p)/(4*a p*(b p)^3*(a p+b p)^3)
/-- Source GARF-CLOSE L257: the symmetric third u scalar jet. -/
noncomputable def phiUUU (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c*(8*(a p)^2+9*a p*b p+3*(b p)^2)/(4*(a p)^5*(a p+b p)^3)
/-- Source GARF-CLOSE L177: the third v scalar jet. -/
noncomputable def phiVVV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c*(3*(a p)^2+9*a p*b p+8*(b p)^2)/(4*(b p)^5*(a p+b p)^3)
/-- Source GARF-CLOSE L261: the mixed uvv logarithmic lapse jet. -/
noncomputable def logUVV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  -c^2*(a p+3*b p)/(2*a p*(b p)^3*(a p+b p)^3)
/-- Source GARF-CLOSE L262 (also verify_garf.py L_vvv): the third v logarithmic lapse jet. -/
noncomputable def logVVV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c^2*(4*(a p)^3+9*(a p)^2*b p+3*a p*(b p)^2-4*(b p)^3)/
    (2*(b p)^6*(a p+b p)^3)

/-- Graph node GARF-EXACT (GARF-CLOSE L255-L256): differentiate the explicit phiU formula. -/
theorem garfExact_phiU_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (phiU c) (phiUU c p) (phiUV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hn : a p*(a p+b p) ≠ 0 := by positivity
  have h := (Jet.const c p).div (hA.mul (hA.add hB)) hn
  convert h using 1
  · funext q
    rfl
  all_goals
    try dsimp only [phiU, phiUU, phiUV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L176 and L258): differentiate the explicit phiUV formula. -/
theorem garfExact_phiUV_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (phiUV c) (phiUUV c p) (phiUVV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hn : 2*a p*b p*(a p+b p)^2 ≠ 0 := by positivity
  have h := (Jet.const c p).div (((hA.scale 2).mul hB).mul ((hA.add hB).pow 2)) hn
  convert h using 1
  · funext q
    rfl
  all_goals
    try dsimp only [phiUV, phiUUV, phiUVV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L257-L258): differentiate the explicit phiUU formula. -/
theorem garfExact_phiUU_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (phiUU c) (phiUUU c p) (phiUUV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hn : 2*(a p)^3*(a p+b p)^2 ≠ 0 := by positivity
  have h := (((hA.scale 2).add hB).scale c).div ((hA.pow 3).scale 2 |>.mul ((hA.add hB).pow 2)) hn
  convert h using 1
  · funext q
    rfl
  all_goals
    try dsimp only [phiUU, phiUUU, phiUUV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L176-L177): differentiate the explicit phiVV formula. -/
theorem garfExact_phiVV_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (phiVV c) (phiUVV c p) (phiVVV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hn : 2*(b p)^3*(a p+b p)^2 ≠ 0 := by positivity
  have h := ((hA.add (hB.scale 2)).scale c).div ((hB.pow 3).scale 2 |>.mul ((hA.add hB).pow 2)) hn
  convert h using 1
  · funext q
    rfl
  all_goals
    try dsimp only [phiVV, phiUVV, phiVVV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L261-L262): differentiate the explicit logVV formula. -/
theorem garfExact_logVV_jet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (logVV c) (logUVV c p) (logVVV c p) p := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hn : (b p)^4*(a p+b p)^2 ≠ 0 := by positivity
  have h := (((hA.pow 2).add (hA.mul hB) |>.sub (hB.pow 2)).scale (c^2)).div ((hB.pow 4).mul ((hA.add hB).pow 2)) hn
  convert h using 1
  · funext q
    rfl
  all_goals
    try dsimp only [logVV, logUVV, logVVV]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
    ring

/-- Graph node GARF-EXACT (GARF-CLOSE L171): all second radius derivatives vanish. -/
theorem garfExact_radius_second {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 (partialU D0 radius) p = 0 ∧ partialV D0 (partialU D0 radius) p = 0 ∧
    partialU D0 (partialV D0 radius) p = 0 ∧ partialV D0 (partialV D0 radius) p = 0 := by
  have hU : EqOn (partialU D0 radius) (fun _ => (-(1/2) : ℝ)) D0 :=
    fun q hq => ((garfExact_radius_jet q).partials hq).1
  have hV : EqOn (partialV D0 radius) (fun _ => (1/2 : ℝ)) D0 :=
    fun q hq => ((garfExact_radius_jet q).partials hq).2
  rw [partialU_congr hU hp, partialV_congr hU hp,
    partialU_congr hV hp, partialV_congr hV hp]
  exact ⟨((Jet.const (-(1/2)) p).partials hp).1, ((Jet.const (-(1/2)) p).partials hp).2,
    ((Jet.const (1/2) p).partials hp).1, ((Jet.const (1/2) p).partials hp).2⟩

/-- Graph node GARF-EXACT (GARF-CLOSE L174-L177 and L255-L258): all scalar jets needed
for the centre table, with actual iterated within-domain derivatives. -/
theorem garfExact_scalar_jets (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 (partialU D0 (phi c)) p = phiUU c p ∧
    partialU D0 (partialU D0 (partialU D0 (phi c))) p = phiUUU c p ∧
    partialU D0 (partialU D0 (partialV D0 (phi c))) p = phiUUV c p ∧
    partialU D0 (partialV D0 (partialV D0 (phi c))) p = phiUVV c p ∧
    partialV D0 (partialV D0 (partialV D0 (phi c))) p = phiVVV c p := by
  have hU : EqOn (partialU D0 (phi c)) (phiU c) D0 :=
    fun q hq => ((garfExact_phi_jet c hq).partials hq).1
  have hUU : EqOn (partialU D0 (partialU D0 (phi c))) (phiUU c) D0 := by
    intro q hq
    exact (partialU_congr hU hq).trans (((garfExact_phiU_jet c hq).partials hq).1)
  have hUV : EqOn (partialU D0 (partialV D0 (phi c))) (phiUV c) D0 :=
    fun q hq => (garfExact_second c hq).1
  have hVV : EqOn (partialV D0 (partialV D0 (phi c))) (phiVV c) D0 :=
    fun q hq => (garfExact_second c hq).2.1
  rw [hUU hp, partialU_congr hUU hp, partialU_congr hUV hp,
    partialU_congr hVV hp, partialV_congr hVV hp]
  exact ⟨rfl, ((garfExact_phiUU_jet c hp).partials hp).1,
    ((garfExact_phiUV_jet c hp).partials hp).1,
    ((garfExact_phiVV_jet c hp).partials hp).1,
    ((garfExact_phiVV_jet c hp).partials hp).2⟩

/-- Graph node GARF-EXACT (GARF-CLOSE L261-L262): the differentiated lapse jets in the centre table. -/
theorem garfExact_lapse_third (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 (partialV D0 (partialV D0 (logLapse c))) p = logUVV c p ∧
    partialV D0 (partialV D0 (partialV D0 (logLapse c))) p = logVVV c p := by
  have hVV : EqOn (partialV D0 (partialV D0 (logLapse c))) (logVV c) D0 :=
    fun q hq => (garfExact_second c hq).2.2.2
  rw [partialU_congr hVV hp, partialV_congr hVV hp]
  exact (garfExact_logVV_jet c hp).partials hp

/-- Graph node GARF-EXACT (GARF-CLOSE L253-L262): the complete stated centre jet table.
The positive parameter a in that table is `a (u,u) = sqrt(-u)`. -/
theorem garfExact_centre_jets (c u : ℝ) (hu : u < 0) :
    partialU D0 (partialU D0 (phi c)) (u,u) = 3*c/(8*(a (u,u))^4) ∧
    partialU D0 (partialV D0 (phi c)) (u,u) = c/(8*(a (u,u))^4) ∧
    partialV D0 (partialV D0 (phi c)) (u,u) = 3*c/(8*(a (u,u))^4) ∧
    partialU D0 (partialU D0 (partialU D0 (phi c))) (u,u) = 5*c/(8*(a (u,u))^6) ∧
    partialU D0 (partialU D0 (partialV D0 (phi c))) (u,u) = c/(8*(a (u,u))^6) ∧
    partialU D0 (partialV D0 (partialV D0 (phi c))) (u,u) = c/(8*(a (u,u))^6) ∧
    partialV D0 (partialV D0 (partialV D0 (phi c))) (u,u) = 5*c/(8*(a (u,u))^6) ∧
    partialU D0 (partialV D0 (logLapse c)) (u,u) = -c^2/(4*(a (u,u))^4) ∧
    partialV D0 (partialV D0 (logLapse c)) (u,u) = c^2/(4*(a (u,u))^4) ∧
    partialU D0 (partialV D0 (partialV D0 (logLapse c))) (u,u) = -c^2/(4*(a (u,u))^6) ∧
    partialV D0 (partialV D0 (partialV D0 (logLapse c))) (u,u) = 3*c^2/(4*(a (u,u))^6) := by
  have hp : (u,u) ∈ D0 := ⟨le_rfl, hu⟩
  have ha := (garfExact_roots hp).1
  have hab : b (u,u) = a (u,u) := rfl
  have hs := garfExact_second c hp
  have ht := garfExact_scalar_jets c hp
  have hL := garfExact_lapse_third c hp
  rw [ht.1, hs.1, hs.2.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2,
    hs.2.2.1, hs.2.2.2, hL.1, hL.2]
  dsimp only [phiUU, phiUV, phiVV, phiUUU, phiUUV, phiUVV, phiVVV,
    logUV, logVV, logUVV, logVVV]
  rw [hab]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    field_simp [ha.ne'] <;> ring

/-- Graph node GARF-EXACT (GARF-CLOSE L235-L236): the frozen translated Hawking mass formula. -/
theorem garfExact_mass_formula (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    hawkingMass 0 D0 (lapse c) radius p = 1-(lapse c p)⁻¹ := by
  unfold hawkingMass
  rw [((garfExact_radius_jet p).partials hp).1, ((garfExact_radius_jet p).partials hp).2]
  ring

/-- Graph node GARF-EXACT (GARF-CLOSE L235-L236): both derivatives of the actual frozen mass. -/
theorem garfExact_mass_partials (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 (hawkingMass 0 D0 (lapse c) radius) p = logU c p/lapse c p ∧
    partialV D0 (hawkingMass 0 D0 (lapse c) radius) p = logV c p/lapse c p := by
  have hn := (garfExact_lapse_pos c p).1.ne'
  have hQ := garfExact_lapse_jet c hp
  have hJ : Jet (fun q => 1-(lapse c q)⁻¹) (logU c p/lapse c p) (logV c p/lapse c p) p := by
    have h := (Jet.const 1 p).sub ((Jet.const 1 p).div hQ hn)
    convert h using 1
    · funext q
      simp
    all_goals
      field_simp [hn]
      ring
  have he : EqOn (hawkingMass 0 D0 (lapse c) radius) (fun q => 1-(lapse c q)⁻¹) D0 :=
    fun q hq => garfExact_mass_formula c hq
  rw [partialU_congr he hp, partialV_congr he hp]
  exact hJ.partials hp

/-- Graph node GARF-EXACT (GARF-CLOSE L235-L236): mass and both of its null derivatives vanish on Gamma. -/
theorem garfExact_centre_mass (c u : ℝ) (hu : u < 0) :
    hawkingMass 0 D0 (lapse c) radius (u,u) = 0 ∧
    partialU D0 (hawkingMass 0 D0 (lapse c) radius) (u,u) = 0 ∧
    partialV D0 (hawkingMass 0 D0 (lapse c) radius) (u,u) = 0 := by
  have hp : (u,u) ∈ D0 := ⟨le_rfl, hu⟩
  have hQ := (garfExact_centre c u hu).2.2.2.2.2.2.1
  have hM := garfExact_mass_partials c hp
  rw [garfExact_mass_formula c hp, hM.1, hM.2, hQ]
  simp [logU, logV, a, b]

/-- Graph node GARF-EXACT (GARF-CLOSE L146-L234): the explicit Garfinkle triple is smooth
up to Gamma, has the stated radius and lapse signs, solves all five Lambda=0 equations,
and has precisely the source centre data, for every real c. The additional exact derivative
and centre jet formulas are `garfExact_first`, `garfExact_second`, `garfExact_scalar_jets`,
`garfExact_lapse_third`, and `garfExact_centre_jets`. -/
theorem garfExact (c : ℝ) :
    ContDiffOn ℝ ∞ radius D0 ∧ ContDiffOn ℝ ∞ (lapse c) D0 ∧
    ContDiffOn ℝ ∞ (phi c) D0 ∧ ContDiffOn ℝ ∞ (omega c) D0 ∧
    (∀ p ∈ D0, 0 ≤ radius p ∧ (0 < radius p ↔ p.1 < p.2) ∧
      (radius p = 0 ↔ p.1 = p.2) ∧ 0 < lapse c p ∧ 0 < omega c p) ∧
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 D0 (lapse c) radius (phi c)) ∧
    (∀ u : ℝ, u < 0 → radius (u,u) = 0 ∧ partialU D0 radius (u,u) = -(1/2) ∧
      partialV D0 radius (u,u) = 1/2 ∧ phi c (u,u) = -c*Real.log (-u) ∧
      partialU D0 (phi c) (u,u) = -c/(2*u) ∧ partialV D0 (phi c) (u,u) = -c/(2*u) ∧
      lapse c (u,u) = 1 ∧ omega c (u,u) = 1 ∧
      partialU D0 (lapse c) (u,u) = 0 ∧ partialV D0 (lapse c) (u,u) = 0) := by
  refine ⟨(garfExact_smooth c).1, (garfExact_lapse_smooth c).2.1,
    (garfExact_smooth c).2, (garfExact_lapse_smooth c).2.2, ?_,
    garfExact_solution c, garfExact_centre c⟩
  intro p hp
  have hr := garfExact_radius_sign hp
  have hQ := garfExact_lapse_pos c p
  exact ⟨hr.1, hr.2.1, hr.2.2, hQ.1, hQ.2⟩

end CriticalCollapse.GarfExact



