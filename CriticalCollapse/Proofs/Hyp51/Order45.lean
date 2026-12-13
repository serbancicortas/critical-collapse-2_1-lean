module

public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Reg41b.Unconditional
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Proofs.B0.Weight

@[expose] public section

namespace CriticalCollapse.B0.Hyp51

open Set Filter Topology

/-- Local product of nondegenerate coordinate intervals, including one-sided rectangles
ending at V = 0. -/
structure Rectangle where
  I : Set ℝ
  J : Set ℝ
  ordI : I.OrdConnected
  ordJ : J.OrdConnected
  nontrivialI : I.Nontrivial
  nontrivialJ : J.Nontrivial

/-- The local derivative domain in. -/
def Rectangle.domain (Q : Rectangle) : Set (ℝ × ℝ) := Q.I ×ˢ Q.J

/-- Graph node B0-HYP51#order45-existence (L.216): local rectangles have unique derivatives. -/
theorem Rectangle.unique (Q : Rectangle) : UniqueDiffOn ℝ Q.domain :=
  (Calc.uniqueDiffOn_of_ordConnected Q.ordI Q.nontrivialI).prod
    (Calc.uniqueDiffOn_of_ordConnected Q.ordJ Q.nontrivialJ)

/-- Frozen V partials iterated j times. -/
noncomputable def v (Q : Rectangle) (j : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (partialV Q.domain)^[j] f

/-- Graph node B0-HYP51#order45-existence (L.216-229): pure V words lose j orders. -/
theorem v_regular (Q : Rectangle) (j m : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (m + j : ℕ) f Q.domain) :
    ContDiffOn ℝ m (v Q j f) Q.domain :=
  Calc.contDiffOn_iterate_partialV Q.unique j m hf

/-- Graph node B0-HYP51#order45-existence (L.221-229): the equation U V f = H
and C^(k+1)/C^k regularity imply the u-slice derivative U V^(j+1) f = V^j H,
even at the top order where a full Frechet derivative need not exist. -/
theorem mixed_exists (Q : Rectangle) {k : ℕ} (hk : 1 ≤ k) {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f Q.domain)
    (hH : ContDiffOn ℝ k H Q.domain)
    (heq : EqOn (partialU Q.domain (partialV Q.domain f)) H Q.domain)
    (j : ℕ) (hj : j ≤ k) :
    ∀ p ∈ Q.domain, HasDerivWithinAt (fun s => v Q (j + 1) f (s, p.2))
      (v Q j H p) Q.I p.1 := by
  induction j with
  | zero =>
    intro p hp
    have hfv : ContDiffOn ℝ k (partialV Q.domain f) Q.domain :=
      Calc.contDiffOn_partialV Q.unique hf
    have hd := Calc.hasDerivWithinAt_slice_partialU hp.2
      ((hfv.differentiableOn (by exact_mod_cast (show k ≠ 0 by omega))) p hp)
    change HasDerivWithinAt (fun s => partialV Q.domain f (s, p.2))
      (partialU Q.domain (partialV Q.domain f) p) Q.I p.1 at hd
    rw [heq hp] at hd
    exact hd
  | succ j ih =>
    have hg : ContDiffOn ℝ 1 (v Q (j + 1) f) Q.domain :=
      v_regular Q (j + 1) 1 (hf.of_le (by norm_cast; omega))
    have hgu : ContDiffOn ℝ 1 (v Q j H) Q.domain :=
      v_regular Q j 1 (hH.of_le (by norm_cast; omega))
    have hgv : ContinuousOn (v Q (j + 2) f) Q.domain :=
      (v_regular Q (j + 2) 0 (hf.of_le (by norm_cast; omega))).continuousOn
    have hgvu : ContinuousOn (v Q (j + 1) H) Q.domain :=
      (v_regular Q (j + 1) 0 (hH.of_le (by norm_cast; omega))).continuousOn
    apply Calc.b0Schwarz_mixedPartials Q.ordI Q.ordJ Q.nontrivialJ
      hg.continuousOn hgu.continuousOn hgv hgvu (ih (by omega))
    · intro p hp
      simpa only [v, Function.iterate_succ_apply', Rectangle.domain] using
        Calc.hasDerivWithinAt_slice_partialV hp.1 ((hg.differentiableOn one_ne_zero) p hp)
    · intro p hp
      simpa only [v, Function.iterate_succ_apply', Rectangle.domain] using
        Calc.hasDerivWithinAt_slice_partialV hp.1 ((hgu.differentiableOn one_ne_zero) p hp)

/-- V-slice derivative relation, including endpoints. -/
def VD (Q : Rectangle) (f g : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Q.domain, HasDerivWithinAt (fun t => f (p.1, t)) (g p) Q.J p.2

/-- Graph node B0-HYP51#order45-existence (L.216): frozen partials give slice derivatives. -/
theorem vd_partial (Q : Rectangle) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f Q.domain) : VD Q f (partialV Q.domain f) := by
  intro p hp
  exact Calc.hasDerivWithinAt_slice_partialV hp.1 (hf p hp)

/-- Graph node B0-HYP51#order45-existence (L.229-248): a slice derivative agrees
with the frozen derivative whenever the latter is differentiable. -/
theorem vd_eq (Q : Rectangle) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f Q.domain) (hd : VD Q f g) :
    EqOn (partialV Q.domain f) g Q.domain := by
  intro p hp
  have hJ := Calc.uniqueDiffOn_of_ordConnected Q.ordJ Q.nontrivialJ p.2 hp.2
  exact ((vd_partial Q hf p hp).derivWithin hJ).symm.trans ((hd p hp).derivWithin hJ)

/-- Graph node B0-HYP51#order45-existence (L.229-248): slice derivatives respect equality. -/
theorem VD.congr {Q : Rectangle} {f g f' g' : ℝ × ℝ → ℝ} (h : VD Q f g)
    (hf : EqOn f' f Q.domain) (hg : EqOn g' g Q.domain) : VD Q f' g' := by
  intro p hp
  rw [hg hp]
  exact (h p hp).congr_of_mem (fun t ht => hf ⟨hp.1, ht⟩) hp.2

/-- Two consecutive V-slice derivatives. -/
def V2 (Q : Rectangle) (f f1 f2 : ℝ × ℝ → ℝ) : Prop := VD Q f f1 ∧ VD Q f1 f2

/-- Three consecutive V-slice derivatives. -/
def V3 (Q : Rectangle) (f f1 f2 f3 : ℝ × ℝ → ℝ) : Prop :=
  V2 Q f f1 f2 ∧ VD Q f2 f3

/-- Graph node B0-HYP51#order45-existence (L.216): C^n fields have consecutive V jets. -/
theorem vd_v (Q : Rectangle) (j : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (1 + j : ℕ) f Q.domain) : VD Q (v Q j f) (v Q (j+1) f) := by
  simpa only [v, Function.iterate_succ_apply'] using
    vd_partial Q ((v_regular Q j 1 hf).differentiableOn one_ne_zero)

/-- Graph node B0-HYP51#order45-existence (L.229-248): two frozen V derivatives. -/
theorem v2_frozen (Q : Rectangle) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f Q.domain) : V2 Q f (v Q 1 f) (v Q 2 f) :=
  ⟨vd_v Q 0 (hf.of_le (by norm_num)), vd_v Q 1 hf⟩

/-- Graph node B0-HYP51#order45-existence (L.243-248): three frozen V derivatives. -/
theorem v3_frozen (Q : Rectangle) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f Q.domain) : V3 Q f (v Q 1 f) (v Q 2 f) (v Q 3 f) :=
  ⟨v2_frozen Q (hf.of_le (by norm_num)), vd_v Q 2 hf⟩

/-- Graph node B0-HYP51#order45-existence (L.229-248): identify a computed two-jet. -/
theorem v2_eq (Q : Rectangle) {f f1 f2 : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f Q.domain) (h : V2 Q f f1 f2) :
    EqOn (v Q 1 f) f1 Q.domain ∧ EqOn (v Q 2 f) f2 Q.domain := by
  have he := vd_eq Q (hf.differentiableOn (by norm_num)) h.1
  refine ⟨he, ?_⟩
  have hd : VD Q (v Q 1 f) f2 := h.2.congr he (fun _ _ => rfl)
  exact vd_eq Q ((v_regular Q 1 1 hf).differentiableOn one_ne_zero) hd

/-- Graph node B0-HYP51#order45-existence (L.243-248): identify a computed three-jet. -/
theorem v3_eq (Q : Rectangle) {f f1 f2 f3 : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f Q.domain) (h : V3 Q f f1 f2 f3) :
    EqOn (v Q 1 f) f1 Q.domain ∧ EqOn (v Q 2 f) f2 Q.domain ∧
      EqOn (v Q 3 f) f3 Q.domain := by
  obtain ⟨h1,h2⟩ := v2_eq Q (hf.of_le (by norm_num)) h.1
  refine ⟨h1,h2,?_⟩
  exact vd_eq Q ((v_regular Q 2 1 hf).differentiableOn one_ne_zero)
    (h.2.congr h2 (fun _ _ => rfl))

/-- Graph node B0-HYP51#order45-existence (F1-F5): Leibniz rule through two derivatives. -/
theorem v2_mul {Q : Rectangle} {f f1 f2 g g1 g2 : ℝ × ℝ → ℝ}
    (hf : V2 Q f f1 f2) (hg : V2 Q g g1 g2) :
    V2 Q (fun p => f p * g p) (fun p => f1 p * g p + f p * g1 p)
      (fun p => f2 p * g p + 2 * f1 p * g1 p + f p * g2 p) := by
  constructor
  · intro p hp
    exact (hf.1 p hp).mul (hg.1 p hp)
  · intro p hp
    convert (((hf.2 p hp).mul (hg.1 p hp)).add
      ((hf.1 p hp).mul (hg.2 p hp))) using 1
    ring

/-- Graph node B0-HYP51#order45-existence (F5): Leibniz rule through three derivatives. -/
theorem v3_mul {Q : Rectangle} {f f1 f2 f3 g g1 g2 g3 : ℝ × ℝ → ℝ}
    (hf : V3 Q f f1 f2 f3) (hg : V3 Q g g1 g2 g3) :
    V3 Q (fun p => f p * g p) (fun p => f1 p * g p + f p * g1 p)
      (fun p => f2 p * g p + 2 * f1 p * g1 p + f p * g2 p)
      (fun p => f3 p * g p + 3 * f2 p * g1 p + 3 * f1 p * g2 p + f p * g3 p) := by
  refine ⟨v2_mul hf.1 hg.1, ?_⟩
  intro p hp
  convert ((((hf.2 p hp).mul (hg.1.1 p hp)).add
    (((hf.1.2 p hp).const_mul 2).mul (hg.1.2 p hp))).add
      ((hf.1.1 p hp).mul (hg.2 p hp))) using 1
  ring

/-- Graph node B0-HYP51#order45-existence (F1-F3): sum of two-jets. -/
theorem v2_add {Q : Rectangle} {f f1 f2 g g1 g2 : ℝ × ℝ → ℝ}
    (hf : V2 Q f f1 f2) (hg : V2 Q g g1 g2) :
    V2 Q (fun p => f p + g p) (fun p => f1 p + g1 p) (fun p => f2 p + g2 p) :=
  ⟨fun p hp => (hf.1 p hp).add (hg.1 p hp), fun p hp => (hf.2 p hp).add (hg.2 p hp)⟩

/-- Graph node B0-HYP51#order45-existence (F1-F5): constant multiple of a two-jet. -/
theorem v2_scale {Q : Rectangle} {f f1 f2 : ℝ × ℝ → ℝ} (c : ℝ)
    (hf : V2 Q f f1 f2) :
    V2 Q (fun p => c*f p) (fun p => c*f1 p) (fun p => c*f2 p) :=
  ⟨fun p hp => (hf.1 p hp).const_mul c, fun p hp => (hf.2 p hp).const_mul c⟩

/-- Graph node B0-HYP51#order45-existence (F5): constant multiple of a three-jet. -/
theorem v3_scale {Q : Rectangle} {f f1 f2 f3 : ℝ × ℝ → ℝ} (c : ℝ)
    (hf : V3 Q f f1 f2 f3) :
    V3 Q (fun p => c*f p) (fun p => c*f1 p) (fun p => c*f2 p) (fun p => c*f3 p) :=
  ⟨v2_scale c hf.1, fun p hp => (hf.2 p hp).const_mul c⟩

/-- Graph node B0-HYP51#order45-existence (L.244-248): exponential two-jet. -/
theorem v2_exp {Q : Rectangle} {f f1 f2 : ℝ × ℝ → ℝ} (hf : V2 Q f f1 f2) :
    V2 Q (fun p => Real.exp (f p)) (fun p => Real.exp (f p)*f1 p)
      (fun p => Real.exp (f p)*(f2 p + f1 p^2)) := by
  refine ⟨fun p hp => (hf.1 p hp).exp, ?_⟩
  intro p hp
  convert ((hf.1 p hp).exp.mul (hf.2 p hp)) using 1
  ring

/-- Graph node B0-HYP51#order45-existence (L.244-248): exponential three-jet. -/
theorem v3_exp {Q : Rectangle} {f f1 f2 f3 : ℝ × ℝ → ℝ} (hf : V3 Q f f1 f2 f3) :
    V3 Q (fun p => Real.exp (f p)) (fun p => Real.exp (f p)*f1 p)
      (fun p => Real.exp (f p)*(f2 p + f1 p^2))
      (fun p => Real.exp (f p)*(f3 p + 3*f2 p*f1 p + f1 p^3)) := by
  refine ⟨v2_exp hf.1, ?_⟩
  intro p hp
  convert ((hf.1.1 p hp).exp.mul ((hf.2 p hp).add ((hf.1.2 p hp).pow 2)))
    using 1
  dsimp
  ring

/-- Graph node B0-HYP51#order45-existence (F1, L.234-235): reciprocal two-jet. -/
theorem v2_inv {Q : Rectangle} {f f1 f2 : ℝ × ℝ → ℝ} (hf : V2 Q f f1 f2)
    (hn : ∀ p ∈ Q.domain, f p ≠ 0) :
    V2 Q (fun p => (f p)⁻¹) (fun p => -f1 p / f p^2)
      (fun p => -f2 p / f p^2 + 2*f1 p^2 / f p^3) := by
  refine ⟨fun p hp => (hf.1 p hp).inv (hn p hp), ?_⟩
  intro p hp
  convert ((hf.2 p hp).neg.div ((hf.1 p hp).pow 2) (pow_ne_zero 2 (hn p hp)))
    using 1
  dsimp
  field_simp [hn p hp]
  ring

/-- Graph node B0-HYP51#order45-existence (L.229-248): two-jets respect equality. -/
theorem V2.congr {Q : Rectangle} {f f1 f2 g g1 g2 : ℝ × ℝ → ℝ}
    (h : V2 Q f f1 f2) (h0 : EqOn g f Q.domain) (h1 : EqOn g1 f1 Q.domain)
    (h2 : EqOn g2 f2 Q.domain) : V2 Q g g1 g2 :=
  ⟨h.1.congr h0 h1, h.2.congr h1 h2⟩

/-- Graph node B0-HYP51#order45-existence (L.243-248): three-jets respect equality. -/
theorem V3.congr {Q : Rectangle} {f f1 f2 f3 g g1 g2 g3 : ℝ × ℝ → ℝ}
    (h : V3 Q f f1 f2 f3) (h0 : EqOn g f Q.domain) (h1 : EqOn g1 f1 Q.domain)
    (h2 : EqOn g2 f2 Q.domain) (h3 : EqOn g3 f3 Q.domain) : V3 Q g g1 g2 g3 :=
  ⟨h.1.congr h0 h1 h2, h.2.congr h2 h3⟩

/-- Omega-bar squared is exp ell, where ell is its logarithm.
This parametrizes exactly the positive lapse, without adding a separate field. -/
noncomputable def om (ell : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (ell p)

/-- Numerator N in the scalar mixed equation. -/
noncomputable def numerator (Q : Rectangle) (r phi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU Q.domain r p * v Q 1 phi p + v Q 1 r p * partialU Q.domain phi p

/-- Scalar mixed source G_phi. -/
noncomputable def G (Q : Rectangle) (r phi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(numerator Q r phi p * (1 / (2 * r p)))

/-- Log lapse mixed source H_ell. -/
noncomputable def HL (Q : Rectangle) (Λ : ℝ) (ell phi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialU Q.domain phi p * v Q 1 phi p) + Λ/2 * om ell p

/-- Radius mixed source H_r. -/
noncomputable def HR (Λ : ℝ) (ell r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Λ/2 * (om ell p * r p)

/-- Exactly the analytic hypotheses of B0-HYP51#order45-existence
: C3 scalar and log lapse, C4 radius, positivity, and E_phi/E_ell/E_r.
All derivatives are the frozen within-domain partials. -/
structure Inputs (Q : Rectangle) (Λ : ℝ) (r ell phi : ℝ × ℝ → ℝ) : Prop where
  phi_regular : ContDiffOn ℝ 3 phi Q.domain
  ell_regular : ContDiffOn ℝ 3 ell Q.domain
  r_regular : ContDiffOn ℝ 4 r Q.domain
  r_pos : ∀ p ∈ Q.domain, 0 < r p
  scalar_eq : EqOn (partialU Q.domain (partialV Q.domain phi)) (G Q r phi) Q.domain
  lapse_eq : EqOn (partialU Q.domain (partialV Q.domain ell)) (HL Q Λ ell phi) Q.domain
  radius_eq : EqOn (partialU Q.domain (partialV Q.domain r)) (HR Λ ell r) Q.domain

/-- Graph node B0-HYP51#order45-existence (L.216-220): the scalar source is C2. -/
theorem G_regular {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) : ContDiffOn ℝ 2 (G Q r phi) Q.domain := by
  have hr3 : ContDiffOn ℝ 3 r Q.domain := h.r_regular.of_le (by norm_num)
  have hpU := Calc.contDiffOn_partialU Q.unique (n := 2) h.phi_regular
  have hrU := Calc.contDiffOn_partialU Q.unique (n := 2) hr3
  have hpV := Calc.contDiffOn_partialV Q.unique (n := 2) h.phi_regular
  have hrV := Calc.contDiffOn_partialV Q.unique (n := 2) hr3
  exact ((hrU.mul hpV |>.add (hrV.mul hpU)).mul
    (contDiffOn_const.div (contDiffOn_const.mul (hr3.of_le (by norm_num)))
      (fun p hp => mul_ne_zero (by norm_num) (h.r_pos p hp).ne'))).neg

/-- Graph node B0-HYP51#order45-existence (L.216-220): the log lapse source is C2. -/
theorem HL_regular {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) : ContDiffOn ℝ 2 (HL Q Λ ell phi) Q.domain := by
  exact ((Calc.contDiffOn_partialU Q.unique (n := 2) h.phi_regular).mul
    (Calc.contDiffOn_partialV Q.unique (n := 2) h.phi_regular)).neg.add
    (contDiffOn_const.mul ((h.ell_regular.of_le (by norm_num)).exp))

/-- Graph node B0-HYP51#order45-existence (L.216-220): the radius source is C3. -/
theorem HR_regular {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) : ContDiffOn ℝ 3 (HR Λ ell r) Q.domain :=
  contDiffOn_const.mul (h.ell_regular.exp.mul (h.r_regular.of_le (by norm_num)))

/-- Graph node B0-HYP51#order45-existence (L.221-229): all four required
mixed derivatives exist as u-slice derivatives, with the differentiated mixed sources. -/
theorem order45_exists {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) : ∀ p ∈ Q.domain,
    HasDerivWithinAt (fun s => v Q 3 phi (s,p.2)) (v Q 2 (G Q r phi) p) Q.I p.1 ∧
    HasDerivWithinAt (fun s => v Q 3 ell (s,p.2)) (v Q 2 (HL Q Λ ell phi) p) Q.I p.1 ∧
    HasDerivWithinAt (fun s => v Q 3 r (s,p.2)) (v Q 2 (HR Λ ell r) p) Q.I p.1 ∧
    HasDerivWithinAt (fun s => v Q 4 r (s,p.2)) (v Q 3 (HR Λ ell r) p) Q.I p.1 := by
  intro p hp
  exact ⟨mixed_exists Q (by norm_num : 1 ≤ 2) h.phi_regular (G_regular h) h.scalar_eq 2 le_rfl p hp,
    mixed_exists Q (by norm_num : 1 ≤ 2) h.ell_regular (HL_regular h) h.lapse_eq 2 le_rfl p hp,
    mixed_exists Q (by norm_num : 1 ≤ 3) h.r_regular (HR_regular h) h.radius_eq 2 (by omega) p hp,
    mixed_exists Q (by norm_num : 1 ≤ 3) h.r_regular (HR_regular h) h.radius_eq 3 le_rfl p hp⟩

/-- The actual jets evaluated along a trace gamma, for use by the landed B0-WEIGHT carrier
(gamma u = (u,0) on the cone). Top mixed entries are the
differentiated sources, certified as derivatives by order45_exists. -/
noncomputable def jet (Q : Rectangle) (Λ : ℝ) (r ell phi : ℝ × ℝ → ℝ)
    (gamma : ℝ → ℝ × ℝ) : C0Jet where
  r := fun u => r (gamma u)
  rU := fun u => partialU Q.domain r (gamma u)
  rV := fun u => v Q 1 r (gamma u)
  rVV := fun u => v Q 2 r (gamma u)
  rVVV := fun u => v Q 3 r (gamma u)
  rUV := fun u => v Q 1 (partialU Q.domain r) (gamma u)
  rUVV := fun u => v Q 2 (partialU Q.domain r) (gamma u)
  rUVVV := fun u => v Q 2 (HR Λ ell r) (gamma u)
  rUVVVV := fun u => v Q 3 (HR Λ ell r) (gamma u)
  phiU := fun u => partialU Q.domain phi (gamma u)
  phiV := fun u => v Q 1 phi (gamma u)
  phiVV := fun u => v Q 2 phi (gamma u)
  phiVVV := fun u => v Q 3 phi (gamma u)
  phiUV := fun u => v Q 1 (partialU Q.domain phi) (gamma u)
  phiUVV := fun u => v Q 2 (partialU Q.domain phi) (gamma u)
  phiUVVV := fun u => v Q 2 (G Q r phi) (gamma u)
  ellV := fun u => v Q 1 ell (gamma u)
  ellVV := fun u => v Q 2 ell (gamma u)
  ellVVV := fun u => v Q 3 ell (gamma u)
  ellUVV := fun u => v Q 1 (HL Q Λ ell phi) (gamma u)
  ellUVVV := fun u => v Q 2 (HL Q Λ ell phi) (gamma u)
  Om := fun u => om ell (gamma u)
  OmV := fun u => v Q 1 (om ell) (gamma u)
  OmVV := fun u => v Q 2 (om ell) (gamma u)
  OmVVV := fun u => v Q 3 (om ell) (gamma u)

/-- Graph node B0-HYP51#order45-existence (L.244-248): all three Omega-bar identities. -/
theorem omega_formulas {Q : Rectangle} {ell : ℝ × ℝ → ℝ}
    (h : ContDiffOn ℝ 3 ell Q.domain) :
    EqOn (v Q 1 (om ell)) (fun p => om ell p * v Q 1 ell p) Q.domain ∧
    EqOn (v Q 2 (om ell)) (fun p => om ell p * (v Q 2 ell p + v Q 1 ell p ^ 2)) Q.domain ∧
    EqOn (v Q 3 (om ell))
      (fun p => om ell p * (v Q 3 ell p + 3*v Q 2 ell p*v Q 1 ell p + v Q 1 ell p^3))
      Q.domain :=
  v3_eq Q h.exp (v3_exp (v3_frozen Q h))

/-- Graph node B0-HYP51#order45-existence (L.216): rectangles are limits of their interiors. -/
theorem Rectangle.interiorDense (Q : Rectangle) : Q.domain ⊆ closure (interior Q.domain) := by
  have hc : Convex ℝ Q.domain := Q.ordI.convex.prod Q.ordJ.convex
  have hi : (interior Q.domain).Nonempty := by
    rw [Rectangle.domain, interior_prod_eq]
    exact (Calc.interior_nonempty_of_ordConnected Q.ordI Q.nontrivialI).prod
      (Calc.interior_nonempty_of_ordConnected Q.ordJ Q.nontrivialJ)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure

/-- Graph node B0-HYP51#order45-existence (L.222-227): lower mixed entries in jet
are precisely U V^j f, by the landed frozen-partial commutation theorem. -/
theorem lower_mixed (Q : Rectangle) (j : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (j+1 : ℕ) f Q.domain) :
    EqOn (v Q j (partialU Q.domain f)) (partialU Q.domain (v Q j f)) Q.domain :=
  Calc.iterate_partialV_partialU_comm Q.unique Q.interiorDense j hf

/-- Graph node B0-HYP51#order45-existence (F2-F3): the two explicit log lapse formulas. -/
theorem lapse_formulas {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) (gamma : ℝ → ℝ × ℝ) {u : ℝ}
    (hp : gamma u ∈ Q.domain) :
    (jet Q Λ r ell phi gamma).ellUVV u = (jet Q Λ r ell phi gamma).rhsF2 Λ u ∧
    (jet Q Λ r ell phi gamma).ellUVVV u = (jet Q Λ r ell phi gamma).rhsF3 Λ u := by
  have hu : ContDiffOn ℝ 2 (partialU Q.domain phi) Q.domain :=
    Calc.contDiffOn_partialU Q.unique h.phi_regular
  have hv : ContDiffOn ℝ 2 (v Q 1 phi) Q.domain :=
    v_regular Q 1 2 h.phi_regular
  have hj := v2_add (v2_scale (-1) (v2_mul (v2_frozen Q hu) (v2_frozen Q hv)))
    (v2_scale (Λ/2) (v2_exp (v2_frozen Q (h.ell_regular.of_le (by norm_num)))))
  have hj' : V2 Q (HL Q Λ ell phi)
      (fun p => -(v Q 1 (partialU Q.domain phi) p * v Q 1 phi p) -
        partialU Q.domain phi p * v Q 2 phi p + Λ/2 * om ell p * v Q 1 ell p)
      (fun p => -(v Q 2 (partialU Q.domain phi) p * v Q 1 phi p) -
        2 * v Q 1 (partialU Q.domain phi) p * v Q 2 phi p -
        partialU Q.domain phi p * v Q 3 phi p +
        Λ/2 * om ell p * (v Q 2 ell p + v Q 1 ell p^2)) := by
    apply hj.congr
    · intro p _; dsimp [HL,om]; ring
    · intro p _; dsimp [om,v]; ring
    · intro p _; dsimp [om,v]; ring
  obtain ⟨h1,h2⟩ := v2_eq Q (HL_regular h) hj'
  constructor
  · change v Q 1 (HL Q Λ ell phi) (gamma u) = _
    rw [h1 hp]
    dsimp [jet,C0Jet.rhsF2]
    ring
  · change v Q 2 (HL Q Λ ell phi) (gamma u) = _
    rw [h2 hp]
    dsimp [jet,C0Jet.rhsF3]
    ring

/-- Graph node B0-HYP51#order45-existence (F4-F5): the two explicit radius formulas. -/
theorem radius_formulas {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) (gamma : ℝ → ℝ × ℝ) {u : ℝ}
    (hp : gamma u ∈ Q.domain) :
    (jet Q Λ r ell phi gamma).rUVVV u = (jet Q Λ r ell phi gamma).rhsF4 Λ u ∧
    (jet Q Λ r ell phi gamma).rUVVVV u = (jet Q Λ r ell phi gamma).rhsF5 Λ u := by
  have ho : ContDiffOn ℝ 3 (om ell) Q.domain := h.ell_regular.exp
  have hr3 : ContDiffOn ℝ 3 r Q.domain := h.r_regular.of_le (by norm_num)
  have hj := v3_scale (Λ/2) (v3_mul (v3_frozen Q ho) (v3_frozen Q hr3))
  obtain ⟨_,h2,h3⟩ := v3_eq Q (HR_regular h) hj
  constructor
  · change v Q 2 (HR Λ ell r) (gamma u) = _
    rw [h2 hp]
    dsimp [jet,C0Jet.rhsF4]
  · change v Q 3 (HR Λ ell r) (gamma u) = _
    rw [h3 hp]
    dsimp [jet,C0Jet.rhsF5]
    ring

/-- The first V derivative of N,. -/
noncomputable def N1 (Q : Rectangle) (r phi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  v Q 1 (partialU Q.domain r) p * v Q 1 phi p +
  partialU Q.domain r p * v Q 2 phi p + v Q 2 r p * partialU Q.domain phi p +
  v Q 1 r p * v Q 1 (partialU Q.domain phi) p

/-- The second V derivative of N,. -/
noncomputable def N2 (Q : Rectangle) (r phi : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  v Q 2 (partialU Q.domain r) p * v Q 1 phi p +
  2 * v Q 1 (partialU Q.domain r) p * v Q 2 phi p +
  partialU Q.domain r p * v Q 3 phi p + v Q 3 r p * partialU Q.domain phi p +
  2 * v Q 2 r p * v Q 1 (partialU Q.domain phi) p +
  v Q 1 r p * v Q 2 (partialU Q.domain phi) p

/-- M = 1/(2r),. -/
noncomputable def M (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 1 / (2 * r p)

/-- The first V derivative of M,. -/
noncomputable def M1 (Q : Rectangle) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -v Q 1 r p / (2 * r p^2)

/-- The second V derivative of M,. -/
noncomputable def M2 (Q : Rectangle) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -v Q 2 r p / (2 * r p^2) + v Q 1 r p^2 / r p^3

/-- Graph node B0-HYP51#order45-existence (F1): the numerator and its displayed derivatives. -/
theorem numerator_jet {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) : V2 Q (numerator Q r phi) (N1 Q r phi) (N2 Q r phi) := by
  have hr3 : ContDiffOn ℝ 3 r Q.domain := h.r_regular.of_le (by norm_num)
  have hru := v2_frozen Q (Calc.contDiffOn_partialU Q.unique hr3)
  have hrv := v2_frozen Q (v_regular Q 1 2 hr3)
  have hpu := v2_frozen Q (Calc.contDiffOn_partialU Q.unique h.phi_regular)
  have hpv := v2_frozen Q (v_regular Q 1 2 h.phi_regular)
  apply (v2_add (v2_mul hru hpv) (v2_mul hrv hpu)).congr
  · intro p _; rfl
  · intro p _; dsimp [N1,v]; ring
  · intro p _; dsimp [N2,v]; ring

/-- Graph node B0-HYP51#order45-existence (F1): reciprocal factor and its displayed derivatives. -/
theorem reciprocal_jet {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) : V2 Q (M r) (M1 Q r) (M2 Q r) := by
  have hj := v2_scale (1/2 : ℝ) (v2_inv (v2_frozen Q (h.r_regular.of_le (by norm_num)))
    (fun p hp => (h.r_pos p hp).ne'))
  apply hj.congr
  · intro p _; dsimp [M]; ring
  · intro p _; dsimp [M1]; ring
  · intro p _; dsimp [M2]; ring

/-- Graph node B0-HYP51#order45-existence (F1): the explicit scalar formula,
with all factors of order at most three. -/
theorem scalar_formula {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) (gamma : ℝ → ℝ × ℝ) {u : ℝ}
    (hp : gamma u ∈ Q.domain) :
    (jet Q Λ r ell phi gamma).phiUVVV u = (jet Q Λ r ell phi gamma).rhsF1 u := by
  have hj := v2_scale (-1) (v2_mul (numerator_jet h) (reciprocal_jet h))
  have hj' : V2 Q (G Q r phi)
      (fun p => -(N1 Q r phi p * M r p + numerator Q r phi p * M1 Q r p))
      (fun p => -(N2 Q r phi p * M r p + 2 * N1 Q r phi p * M1 Q r p +
        numerator Q r phi p * M2 Q r p)) := by
    apply hj.congr
    · intro p _; dsimp [G,M]; ring
    · intro p _; ring
    · intro p _; ring
  have he := (v2_eq Q (G_regular h) hj').2 hp
  exact he

/-- Graph node B0-HYP51#order45-existence (F1-F5 and L.244-248): the exact
landed B0-WEIGHT formula interface, on every trace contained in the rectangle.
For the cone take gamma u = (u,0); containment is solely the geometric domain condition. -/
theorem formulas {Q : Rectangle} {Λ uIn : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) {gamma : ℝ → ℝ × ℝ}
    (hg : ∀ u ∈ Ico uIn 0, gamma u ∈ Q.domain) :
    (jet Q Λ r ell phi gamma).Formulas Λ uIn := by
  obtain ⟨ho1,ho2,ho3⟩ := omega_formulas h.ell_regular
  exact {
    f1 := fun u hu => scalar_formula h gamma (hg u hu)
    f2 := fun u hu => (lapse_formulas h gamma (hg u hu)).1
    f3 := fun u hu => (lapse_formulas h gamma (hg u hu)).2
    f4 := fun u hu => (radius_formulas h gamma (hg u hu)).1
    f5 := fun u hu => (radius_formulas h gamma (hg u hu)).2
    omV := fun u hu => ho1 (hg u hu)
    omVV := fun u hu => ho2 (hg u hu)
    omVVV := fun u hu => ho3 (hg u hu) }

/-- Graph node B0-HYP51#order45-existence (L.222-227): below the top order,
the mixed derivative is also the frozen Frechet partial. -/
theorem mixed_frozen (Q : Rectangle) {k : ℕ} (hk : 1 ≤ k) {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (k+1 : ℕ) f Q.domain)
    (hH : ContDiffOn ℝ k H Q.domain)
    (heq : EqOn (partialU Q.domain (partialV Q.domain f)) H Q.domain)
    (j : ℕ) (hj : j+1 ≤ k) :
    EqOn (partialU Q.domain (v Q (j+1) f)) (v Q j H) Q.domain := by
  intro p hp
  have hv : ContDiffOn ℝ 1 (v Q (j+1) f) Q.domain :=
    v_regular Q (j+1) 1 (hf.of_le (by norm_cast; omega))
  have h1 := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((hv.differentiableOn one_ne_zero) p hp)
  have h2 := mixed_exists Q hk hf hH heq j (by omega) p hp
  have hI := Calc.uniqueDiffOn_of_ordConnected Q.ordI Q.nontrivialI p.1 hp.1
  exact (h1.derivWithin hI).symm.trans (h2.derivWithin hI)

/-- Graph node B0-HYP51#order45-existence (L.221-248): derivative meanings of the
top jet fields, together with the frozen identities for ell_UVV and r_UVVV. -/
theorem jet_derivatives {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) (gamma : ℝ → ℝ × ℝ) {u : ℝ}
    (hp : gamma u ∈ Q.domain) :
    HasDerivWithinAt (fun s => v Q 3 phi (s,(gamma u).2))
      ((jet Q Λ r ell phi gamma).phiUVVV u) Q.I (gamma u).1 ∧
    HasDerivWithinAt (fun s => v Q 3 ell (s,(gamma u).2))
      ((jet Q Λ r ell phi gamma).ellUVVV u) Q.I (gamma u).1 ∧
    HasDerivWithinAt (fun s => v Q 3 r (s,(gamma u).2))
      ((jet Q Λ r ell phi gamma).rUVVV u) Q.I (gamma u).1 ∧
    HasDerivWithinAt (fun s => v Q 4 r (s,(gamma u).2))
      ((jet Q Λ r ell phi gamma).rUVVVV u) Q.I (gamma u).1 ∧
    partialU Q.domain (v Q 2 ell) (gamma u) = (jet Q Λ r ell phi gamma).ellUVV u ∧
    partialU Q.domain (v Q 3 r) (gamma u) = (jet Q Λ r ell phi gamma).rUVVV u := by
  obtain ⟨hp3,hl3,hr3,hr4⟩ := order45_exists h (gamma u) hp
  exact ⟨hp3,hl3,hr3,hr4,
    mixed_frozen Q (by norm_num : 1 ≤ 2) h.ell_regular (HL_regular h) h.lapse_eq
      1 (by norm_num) hp,
    mixed_frozen Q (by norm_num : 1 ≤ 3) h.r_regular (HR_regular h) h.radius_eq
      2 (by norm_num) hp⟩

/-- Graph node B0-HYP51#order45-existence: existence
of all four mixed derivatives and explicit formulas F1-F5 with the Omega-bar squared
identities, under precisely C3/C4, positive radius and the three mixed equations.
The statement is local on products of intervals, exactly as in the source Schwarz argument;
traces gamma u = (u,0) give the cone formulas consumed by B0-WEIGHT. -/
theorem b0Hyp51_order45Existence {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) :
    (∀ p ∈ Q.domain,
      HasDerivWithinAt (fun s => v Q 3 phi (s,p.2)) (v Q 2 (G Q r phi) p) Q.I p.1 ∧
      HasDerivWithinAt (fun s => v Q 3 ell (s,p.2)) (v Q 2 (HL Q Λ ell phi) p) Q.I p.1 ∧
      HasDerivWithinAt (fun s => v Q 3 r (s,p.2)) (v Q 2 (HR Λ ell r) p) Q.I p.1 ∧
      HasDerivWithinAt (fun s => v Q 4 r (s,p.2)) (v Q 3 (HR Λ ell r) p) Q.I p.1) ∧
    (∀ (uIn : ℝ) (gamma : ℝ → ℝ × ℝ),
      (∀ u ∈ Ico uIn 0, gamma u ∈ Q.domain) →
      (jet Q Λ r ell phi gamma).Formulas Λ uIn) :=
  ⟨order45_exists h, fun _ _ hg => formulas h hg⟩

/-- Graph node B0-HYP51#order45-existence (L.221-229): frozen coordinate derivatives
are local in both the function and the derivative domain. -/
theorem partial_eventually {Q T : Rectangle} {p : ℝ × ℝ}
    (he : Q.domain =ᶠ[𝓝 p] T.domain) {f g : ℝ × ℝ → ℝ}
    (hfg : f =ᶠ[𝓝 p] g) (b : Bool) :
    reg41Partial b Q.domain f =ᶠ[𝓝 p] reg41Partial b T.domain g := by
  have hfg' : f =ᶠ[𝓝[univ] p] g := by simpa only [nhdsWithin_univ] using hfg
  have h1 := hfg'.fderivWithin' (𝕜 := ℝ) (subset_univ Q.domain)
  have h2 := fderivWithin_eventually_congr_set (𝕜 := ℝ) (f := g) he
  simp only [nhdsWithin_univ] at h1
  filter_upwards [h1,h2] with q hq1 hq2
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (reg41Dir b)) (hq1.trans hq2)

/-- Graph node B0-HYP51#order45-existence (L.221-229): all pure frozen V words
are local, with no differentiability assumption on an artificial larger domain. -/
theorem v_eventually {Q T : Rectangle} {p : ℝ × ℝ}
    (he : Q.domain =ᶠ[𝓝 p] T.domain) (j : ℕ) {f g : ℝ × ℝ → ℝ}
    (hfg : f =ᶠ[𝓝 p] g) : v Q j f =ᶠ[𝓝 p] v T j g := by
  induction j with
  | zero => exact hfg
  | succ j ih =>
    simpa only [v,Function.iterate_succ_apply',reg41Partial_false] using
      partial_eventually he ih false

/-- Graph node B0-HYP51#order45-existence (L.211): the scalar source is local. -/
theorem G_eventually {Q T : Rectangle} {p : ℝ × ℝ}
    (he : Q.domain =ᶠ[𝓝 p] T.domain) (r phi : ℝ × ℝ → ℝ) :
    G Q r phi =ᶠ[𝓝 p] G T r phi := by
  have hru := partial_eventually he (EventuallyEq.rfl (f := r)) true
  have hpu := partial_eventually he (EventuallyEq.rfl (f := phi)) true
  have hrv := v_eventually he 1 (EventuallyEq.rfl (f := r))
  have hpv := v_eventually he 1 (EventuallyEq.rfl (f := phi))
  simp only [reg41Partial_true] at hru hpu
  filter_upwards [hru,hpu,hrv,hpv] with q h1 h2 h3 h4
  simp only [G,numerator,h1,h2,h3,h4]

/-- Graph node B0-HYP51#order45-existence (L.212): the log lapse source is local. -/
theorem HL_eventually {Q T : Rectangle} {p : ℝ × ℝ}
    (he : Q.domain =ᶠ[𝓝 p] T.domain) (Λ : ℝ) (ell phi : ℝ × ℝ → ℝ) :
    HL Q Λ ell phi =ᶠ[𝓝 p] HL T Λ ell phi := by
  have hpu := partial_eventually he (EventuallyEq.rfl (f := phi)) true
  have hpv := v_eventually he 1 (EventuallyEq.rfl (f := phi))
  simp only [reg41Partial_true] at hpu
  filter_upwards [hpu,hpv] with q h1 h2
  simp only [HL,h1,h2]

/-- Graph node B0-HYP51#order45-existence (L.229-248): every jet entry at a point
is independent of the choice of locally equal coordinate domains. -/
theorem jet_eq {Q T : Rectangle} {p : ℝ × ℝ}
    (he : Q.domain =ᶠ[𝓝 p] T.domain) (Λ : ℝ) (r ell phi : ℝ × ℝ → ℝ) :
    jet Q Λ r ell phi (fun _ => p) = jet T Λ r ell phi (fun _ => p) := by
  have hru := partial_eventually he (EventuallyEq.rfl (f := r)) true
  have hpu := partial_eventually he (EventuallyEq.rfl (f := phi)) true
  simp only [reg41Partial_true] at hru hpu
  have hr (j : ℕ) := (v_eventually he j (EventuallyEq.rfl (f := r))).self_of_nhds
  have hp (j : ℕ) := (v_eventually he j (EventuallyEq.rfl (f := phi))).self_of_nhds
  have hl (j : ℕ) := (v_eventually he j (EventuallyEq.rfl (f := ell))).self_of_nhds
  have ho (j : ℕ) := (v_eventually he j (EventuallyEq.rfl (f := om ell))).self_of_nhds
  have hrum (j : ℕ) := (v_eventually he j hru).self_of_nhds
  have hpum (j : ℕ) := (v_eventually he j hpu).self_of_nhds
  have hg (j : ℕ) := (v_eventually he j (G_eventually he r phi)).self_of_nhds
  have hL (j : ℕ) := (v_eventually he j (HL_eventually he Λ ell phi)).self_of_nhds
  have hR (j : ℕ) := (v_eventually he j (EventuallyEq.rfl (f := HR Λ ell r))).self_of_nhds
  have hru0 := hru.self_of_nhds
  have hpu0 := hpu.self_of_nhds
  simp only [jet, hr, hp, hl, ho, hrum, hpum, hg, hL, hR, hru0, hpu0]

/-- A closed rectangle on the background side of the cone
. -/
def closedRectangle (uIn u1 V1 : ℝ) (hu : uIn < u1) (hV : V1 < 0) : Rectangle where
  I := Icc uIn u1
  J := Icc V1 0
  ordI := ordConnected_Icc
  ordJ := ordConnected_Icc
  nontrivialI := ⟨uIn, ⟨le_rfl,hu.le⟩, u1, ⟨hu.le,le_rfl⟩, hu.ne⟩
  nontrivialJ := ⟨V1, ⟨le_rfl,hV.le⟩, 0, ⟨hV.le,le_rfl⟩, hV.ne⟩

/-- A fixed domain for the one-sided cone jets: the half strip uIn ≤ u < 0, V ≤ 0.
Locally at each cone point this is precisely Region II union C0minus
; values away from that neighbourhood play no role. -/
def coneRectangle (uIn : ℝ) (hu : uIn < 0) : Rectangle where
  I := Ico uIn 0
  J := Iic 0
  ordI := ordConnected_Ico
  ordJ := ordConnected_Iic
  nontrivialI := ⟨uIn, ⟨le_rfl,hu⟩, uIn/2, ⟨by linarith,by linarith⟩, by linarith⟩
  nontrivialJ := ⟨-1, by norm_num, 0, le_rfl, by norm_num⟩

/-- Graph node B0-HYP51#order45-existence (L.221-229): a closed local rectangle
and the fixed half strip agree in a neighbourhood of a cone point strictly below u1. -/
theorem cone_local_domain {uIn u1 V1 u : ℝ} (huIn : uIn < 0) (hu1 : u1 < 0)
    (huI : uIn < u1) (hV : V1 < 0) (hu : u < u1) :
    (closedRectangle uIn u1 V1 huI hV).domain =ᶠ[𝓝 (u,0)]
      (coneRectangle uIn huIn).domain := by
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,0), p.1 < u1 :=
    continuousAt_fst.eventually_lt continuousAt_const hu
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,0), V1 < p.2 :=
    continuousAt_const.eventually_lt continuousAt_snd hV
  filter_upwards [h1,h2] with p hp1 hp2
  apply propext
  change (p ∈ Icc uIn u1 ×ˢ Icc V1 0) ↔ (p ∈ Ico uIn 0 ×ˢ Iic 0)
  constructor
  · rintro ⟨hi,hj⟩
    exact ⟨⟨hi.1,lt_trans hp1 hu1⟩,hj.2⟩
  · rintro ⟨hi,hj⟩
    exact ⟨⟨hi.1,hp1.le⟩,hp2.le,hj⟩

/-- The local reading of precisely the node's hypotheses on all prescribed background
rectangles: C3/C4, r > 0, E_phi, E_ell, E_r.
This carrier assumes no derivative of order four or five and no formula F1-F5.
B0-REG41 supplies the regularity clauses in exactly these closed rectangles. -/
def ConeInputs (n : ℕ) (Λ uIn : ℝ) (r ell phi : ℝ × ℝ → ℝ) : Prop :=
  ∀ (u1 : ℝ) (hu : uIn < u1) (_hu0 : u1 < 0) (V1 : ℝ)
    (_hVC : b0VC n Λ u1 < V1) (hV0 : V1 < 0),
    Inputs (closedRectangle uIn u1 V1 hu hV0) Λ r ell phi

/-- The formula identities at one point, using the
already-landed C0Jet expressions. -/
def FormulasAt (J : C0Jet) (Λ u : ℝ) : Prop :=
  J.phiUVVV u = J.rhsF1 u ∧ J.ellUVV u = J.rhsF2 Λ u ∧
  J.ellUVVV u = J.rhsF3 Λ u ∧ J.rUVVV u = J.rhsF4 Λ u ∧
  J.rUVVVV u = J.rhsF5 Λ u ∧ J.OmV u = J.Om u * J.ellV u ∧
  J.OmVV u = J.Om u * (J.ellVV u + J.ellV u^2) ∧
  J.OmVVV u = J.Om u * (J.ellVVV u + 3*J.ellVV u*J.ellV u + J.ellV u^3)

/-- Graph node B0-HYP51#order45-existence (F1-F5): all formulas at one point. -/
theorem formulasAt {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) (gamma : ℝ → ℝ × ℝ) {u : ℝ}
    (hp : gamma u ∈ Q.domain) : FormulasAt (jet Q Λ r ell phi gamma) Λ u := by
  obtain ⟨ho1,ho2,ho3⟩ := omega_formulas h.ell_regular
  exact ⟨scalar_formula h gamma hp, (lapse_formulas h gamma hp).1,
    (lapse_formulas h gamma hp).2, (radius_formulas h gamma hp).1,
    (radius_formulas h gamma hp).2, ho1 hp, ho2 hp, ho3 hp⟩

/-- Graph node B0-HYP51#order45-existence (F1-F5): formulas transfer between
locally equal domains, so they hold for the actual cone jets. -/
theorem formulasAt_local {Q T : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) (gamma : ℝ → ℝ × ℝ) {u : ℝ}
    (hp : gamma u ∈ Q.domain) (he : Q.domain =ᶠ[𝓝 (gamma u)] T.domain) :
    FormulasAt (jet T Λ r ell phi gamma) Λ u := by
  have hq := formulasAt h (fun _ => gamma u) (u := u) hp
  rw [jet_eq he Λ r ell phi] at hq
  exact hq

/-- Graph node B0-HYP51#order45-existence (L.221-229): u-slice derivatives of
all pure V words transfer from a local closed rectangle to the full half-open u interval. -/
theorem cone_mixed_local {uIn u1 V1 u : ℝ} (huIn : uIn < 0) (hu1 : u1 < 0)
    (huI : uIn < u1) (hV : V1 < 0) (hu : u < u1) {f : ℝ × ℝ → ℝ}
    (j : ℕ) (d : ℝ)
    (hd : HasDerivWithinAt (fun s => v (closedRectangle uIn u1 V1 huI hV) j f (s,0))
      d (Icc uIn u1) u) :
    HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) j f (s,0)) d (Ico uIn 0) u := by
  have he := cone_local_domain huIn hu1 huI hV hu
  have hv := v_eventually he j (EventuallyEq.rfl (f := f))
  have hs : Icc uIn u1 =ᶠ[𝓝 u] Ico uIn 0 := by
    filter_upwards [eventually_lt_nhds hu] with s hs
    apply propext
    change (uIn ≤ s ∧ s ≤ u1) ↔ (uIn ≤ s ∧ s < 0)
    constructor
    · intro h; exact ⟨h.1,lt_trans hs hu1⟩
    · intro h; exact ⟨h.1,hs.le⟩
  have hfun : (fun s => v (coneRectangle uIn huIn) j f (s,0)) =ᶠ[𝓝 u]
      (fun s => v (closedRectangle uIn u1 V1 huI hV) j f (s,0)) :=
    (hv.comp_tendsto (continuousAt_id.prodMk continuousAt_const)).symm
  exact ((hd.congr_set hs).congr_of_eventuallyEq
    (hfun.filter_mono nhdsWithin_le_nhds) hfun.self_of_nhds)

/-- Graph node B0-HYP51#order45-existence: all
formulas hold on the entire cone uIn ≤ u < 0, and all four mixed derivatives exist
within that same half-open u interval, including the initial endpoint.
Only the local C3/C4, positivity and mixed equations from the node are used. -/
theorem b0Hyp51_order45Cone {n : ℕ} {Λ uIn : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0)
    {r ell phi : ℝ × ℝ → ℝ} (h : ConeInputs n Λ uIn r ell phi) :
    (jet (coneRectangle uIn huIn) Λ r ell phi (fun u => (u,0))).Formulas Λ uIn ∧
    ∀ u ∈ Ico uIn 0,
      HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) 3 phi (s,0))
        (v (coneRectangle uIn huIn) 2 (G (coneRectangle uIn huIn) r phi) (u,0)) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) 3 ell (s,0))
        (v (coneRectangle uIn huIn) 2 (HL (coneRectangle uIn huIn) Λ ell phi) (u,0)) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) 3 r (s,0))
        (v (coneRectangle uIn huIn) 2 (HR Λ ell r) (u,0)) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) 4 r (s,0))
        (v (coneRectangle uIn huIn) 3 (HR Λ ell r) (u,0)) (Ico uIn 0) u := by
  have hpoint : ∀ u ∈ Ico uIn 0,
      FormulasAt (jet (coneRectangle uIn huIn) Λ r ell phi (fun u => (u,0))) Λ u ∧
      HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) 3 phi (s,0))
        (v (coneRectangle uIn huIn) 2 (G (coneRectangle uIn huIn) r phi) (u,0)) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) 3 ell (s,0))
        (v (coneRectangle uIn huIn) 2 (HL (coneRectangle uIn huIn) Λ ell phi) (u,0)) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) 3 r (s,0))
        (v (coneRectangle uIn huIn) 2 (HR Λ ell r) (u,0)) (Ico uIn 0) u ∧
      HasDerivWithinAt (fun s => v (coneRectangle uIn huIn) 4 r (s,0))
        (v (coneRectangle uIn huIn) 3 (HR Λ ell r) (u,0)) (Ico uIn 0) u := by
    intro u hu
    obtain ⟨u1,huu1,hu10⟩ := exists_between hu.2
    have huI : uIn < u1 := lt_of_le_of_lt hu.1 huu1
    have hVC : b0VC n Λ u1 < 0 := b0Vchart_neg (b0vC_neg n hΛ hu10)
    obtain ⟨V1,hVV1,hV10⟩ := exists_between hVC
    let Q := closedRectangle uIn u1 V1 huI hV10
    have hq : Inputs Q Λ r ell phi := h u1 huI hu10 V1 hVV1 hV10
    have hmem : (u,0) ∈ Q.domain := ⟨⟨hu.1,huu1.le⟩,hV10.le,le_rfl⟩
    have he : Q.domain =ᶠ[𝓝 (u,0)] (coneRectangle uIn huIn).domain :=
      cone_local_domain huIn hu10 huI hV10 huu1
    obtain ⟨hp,hl,hr3,hr4⟩ := order45_exists hq (u,0) hmem
    have hdP := cone_mixed_local huIn hu10 huI hV10 huu1 3 _ hp
    have hdL := cone_mixed_local huIn hu10 huI hV10 huu1 3 _ hl
    have hdR3 := cone_mixed_local huIn hu10 huI hV10 huu1 3 _ hr3
    have hdR4 := cone_mixed_local huIn hu10 huI hV10 huu1 4 _ hr4
    have hP := (v_eventually he 2 (G_eventually he r phi)).self_of_nhds
    have hL := (v_eventually he 2 (HL_eventually he Λ ell phi)).self_of_nhds
    have hR3 := (v_eventually he 2 (EventuallyEq.rfl (f := HR Λ ell r))).self_of_nhds
    have hR4 := (v_eventually he 3 (EventuallyEq.rfl (f := HR Λ ell r))).self_of_nhds
    rw [hP] at hdP
    rw [hL] at hdL
    rw [hR3] at hdR3
    rw [hR4] at hdR4
    exact ⟨formulasAt_local hq (fun u => (u,0)) hmem he,hdP,hdL,hdR3,hdR4⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,fun u hu => (hpoint u hu).2⟩
  all_goals
    intro u hu
    obtain ⟨a,b,c,d,e,f,g,hh⟩ := (hpoint u hu).1
    assumption

/-- Graph node B0-HYP51#order45-existence (L.213, L.244-248): exp ell parametrizes
a positive squared lapse whose logarithm is exactly ell. -/
theorem log_om (ell : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    0 < om ell p ∧ Real.log (om ell p) = ell p :=
  ⟨Real.exp_pos _,Real.log_exp _⟩

/-- Graph node B0-HYP51#order45-existence (L.213, L.244-248): an existing positive
squared lapse is recovered by the exp-log parametrization. -/
theorem om_of_log {Omega : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : 0 < Omega p) :
    om (fun q => Real.log (Omega q)) p = Omega p := Real.exp_log h

/-- The canonical derivative jet, using frozen U/V partials at all orders covered by C3/C4
and derivWithin of the u slice at the remaining top orders. No mixed source value is placed in this carrier. -/
noncomputable def actualJet (Q : Rectangle) (r ell phi : ℝ × ℝ → ℝ)
    (gamma : ℝ → ℝ × ℝ) : C0Jet :=
  { jet Q 0 r ell phi gamma with
    rUV := fun u => partialU Q.domain (v Q 1 r) (gamma u)
    rUVV := fun u => partialU Q.domain (v Q 2 r) (gamma u)
    rUVVV := fun u => partialU Q.domain (v Q 3 r) (gamma u)
    rUVVVV := fun u => derivWithin (fun s => v Q 4 r (s,(gamma u).2)) Q.I (gamma u).1
    phiUV := fun u => partialU Q.domain (v Q 1 phi) (gamma u)
    phiUVV := fun u => partialU Q.domain (v Q 2 phi) (gamma u)
    phiUVVV := fun u => derivWithin (fun s => v Q 3 phi (s,(gamma u).2)) Q.I (gamma u).1
    ellUVV := fun u => partialU Q.domain (v Q 2 ell) (gamma u)
    ellUVVV := fun u => derivWithin (fun s => v Q 3 ell (s,(gamma u).2)) Q.I (gamma u).1 }

/-- Graph node B0-HYP51#order45-existence (L.221-248): the actual derivative jet
equals the differentiated-source jet, as a consequence of the equations and Schwarz. -/
theorem actualJet_eq {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) {p : ℝ × ℝ} (hp : p ∈ Q.domain) :
    actualJet Q r ell phi (fun _ => p) = jet Q Λ r ell phi (fun _ => p) := by
  obtain ⟨hp3,hl3,_,hr4⟩ := order45_exists h p hp
  have hI := Calc.uniqueDiffOn_of_ordConnected Q.ordI Q.nontrivialI p.1 hp.1
  have hp3' := hp3.derivWithin hI
  have hl3' := hl3.derivWithin hI
  have hr4' := hr4.derivWithin hI
  have hL := mixed_frozen Q (by norm_num : 1 ≤ 2) h.ell_regular (HL_regular h) h.lapse_eq
    1 (by norm_num) hp
  have hR := mixed_frozen Q (by norm_num : 1 ≤ 3) h.r_regular (HR_regular h) h.radius_eq
    2 (by norm_num) hp
  have hruv := lower_mixed Q 1 (h.r_regular.of_le (by norm_num)) hp
  have hruvv := lower_mixed Q 2 (h.r_regular.of_le (by norm_num)) hp
  have hpuv := lower_mixed Q 1 (h.phi_regular.of_le (by norm_num)) hp
  have hpuvv := lower_mixed Q 2 h.phi_regular hp
  simp only [actualJet,jet,hp3',hl3',hr4',hL,hR,hruv,hruvv,hpuv,hpuvv]

/-- Graph node B0-HYP51#order45-existence (F1-F5, L.244-248): formulas for the
canonical derivative jet, rather than chosen values for its top entries. -/
theorem actual_formulasAt {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) (gamma : ℝ → ℝ × ℝ) {u : ℝ}
    (hp : gamma u ∈ Q.domain) : FormulasAt (actualJet Q r ell phi gamma) Λ u := by
  have hh := formulasAt h (fun _ => gamma u) (u := u) hp
  rw [← actualJet_eq h hp] at hh
  exact hh

/-- Graph node B0-HYP51#order45-existence (F1-F5, L.244-248): the exact landed
consumer interface for the canonical, frozen/within-slice derivative jet. -/
theorem b0Hyp51_order45Formulas {Q : Rectangle} {Λ uIn : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) {gamma : ℝ → ℝ × ℝ}
    (hg : ∀ u ∈ Ico uIn 0, gamma u ∈ Q.domain) :
    (actualJet Q r ell phi gamma).Formulas Λ uIn := by
  constructor <;> intro u hu <;>
    obtain ⟨a,b,c,d,e,f,g,hh⟩ := actual_formulasAt h gamma (hg u hu) <;> assumption

/-- Graph node B0-HYP51#order45-existence (L.221-248): the canonical jet is
independent of locally equal coordinate domains and locally equal u-slice intervals. -/
theorem actualJet_domain_eq {Q T : Rectangle} {p : ℝ × ℝ}
    (he : Q.domain =ᶠ[𝓝 p] T.domain) (hI : Q.I =ᶠ[𝓝 p.1] T.I)
    (r ell phi : ℝ × ℝ → ℝ) :
    actualJet Q r ell phi (fun _ => p) = actualJet T r ell phi (fun _ => p) := by
  have hu (j : ℕ) (f : ℝ × ℝ → ℝ) :=
    (partial_eventually he (v_eventually he j (EventuallyEq.rfl (f := f))) true).self_of_nhds
  simp only [reg41Partial_true] at hu
  have hd (j : ℕ) (f : ℝ × ℝ → ℝ) :
      derivWithin (fun s => v Q j f (s,p.2)) Q.I p.1 =
        derivWithin (fun s => v T j f (s,p.2)) T.I p.1 := by
    have hh := (v_eventually he j (EventuallyEq.rfl (f := f))).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
    calc _ = derivWithin (fun s => v T j f (s,p.2)) Q.I p.1 :=
            hh.derivWithin_eq_of_nhds
      _ = _ := derivWithin_congr_set hI
  unfold actualJet
  rw [jet_eq he 0 r ell phi]
  simp only [hu,hd]

/-- Graph node B0-HYP51#order45-existence (L.221-248): the actual global cone jet
is determined by the equations in any one local rectangle. -/
theorem actualJet_eq_local {Q T : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (h : Inputs Q Λ r ell phi) {p : ℝ × ℝ} (hp : p ∈ Q.domain)
    (he : Q.domain =ᶠ[𝓝 p] T.domain) (hI : Q.I =ᶠ[𝓝 p.1] T.I) :
    actualJet T r ell phi (fun _ => p) = jet T Λ r ell phi (fun _ => p) := by
  calc _ = actualJet Q r ell phi (fun _ => p) := (actualJet_domain_eq he hI r ell phi).symm
    _ = jet Q Λ r ell phi (fun _ => p) := actualJet_eq h hp
    _ = _ := jet_eq he Λ r ell phi

/-- Graph node B0-HYP51#order45-existence (L.221-251): F1-F5 and the three
Omega-bar squared identities for the canonical derivative jet on the whole cone. -/
theorem b0Hyp51_order45ConeFormulas {n : ℕ} {Λ uIn : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0)
    {r ell phi : ℝ × ℝ → ℝ} (h : ConeInputs n Λ uIn r ell phi) :
    (actualJet (coneRectangle uIn huIn) r ell phi (fun u => (u,0))).Formulas Λ uIn := by
  have hpoint : ∀ u ∈ Ico uIn 0,
      FormulasAt (actualJet (coneRectangle uIn huIn) r ell phi (fun u => (u,0))) Λ u := by
    intro u hu
    obtain ⟨u1,huu1,hu10⟩ := exists_between hu.2
    have huI : uIn < u1 := lt_of_le_of_lt hu.1 huu1
    have hVC : b0VC n Λ u1 < 0 := b0Vchart_neg (b0vC_neg n hΛ hu10)
    obtain ⟨V1,hVV1,hV10⟩ := exists_between hVC
    let Q := closedRectangle uIn u1 V1 huI hV10
    have hq : Inputs Q Λ r ell phi := h u1 huI hu10 V1 hVV1 hV10
    have hp : (u,0) ∈ Q.domain := ⟨⟨hu.1,huu1.le⟩,hV10.le,le_rfl⟩
    have he : Q.domain =ᶠ[𝓝 (u,0)] (coneRectangle uIn huIn).domain :=
      cone_local_domain huIn hu10 huI hV10 huu1
    have hI : Q.I =ᶠ[𝓝 u] (coneRectangle uIn huIn).I := by
      filter_upwards [eventually_lt_nhds huu1] with s hs
      apply propext
      change (uIn ≤ s ∧ s ≤ u1) ↔ (uIn ≤ s ∧ s < 0)
      constructor
      · intro hh; exact ⟨hh.1,lt_trans hs hu10⟩
      · intro hh; exact ⟨hh.1,hs.le⟩
    have hF := formulasAt_local hq (fun _ => (u,0)) (u := u) hp he
    rw [← actualJet_eq_local hq hp he hI] at hF
    exact hF
  constructor <;> intro u hu <;>
    obtain ⟨a,b,c,d,e,f,g,hh⟩ := hpoint u hu <;> assumption

/-- Graph node B0-HYP51#order45-existence (L.210-220): the three solved mixed
equations follow from the frozen solution carrier; division uses only positive radius.
This bridge also identifies the ell/exp parametrization with the existing positive lapse. -/
theorem inputs_of_solution {Q : Rectangle} {Λ : ℝ} {Omega r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ Q.domain Omega r phi)
    (hr : ∀ p ∈ Q.domain, 0 < r p) :
    Inputs Q Λ r (fun p => Real.log (Omega p)) phi := by
  obtain ⟨_,_,hO,hR,hP,hpos,heq⟩ := hs
  refine ⟨hP,hO.log (fun p hp => (hpos p hp).ne'),hR,hr,?_,?_,?_⟩
  · intro p hp
    have hE := (heq p hp).1
    change partialU Q.domain (partialV Q.domain phi) p =
      -((partialU Q.domain r p * partialV Q.domain phi p +
        partialV Q.domain r p * partialU Q.domain phi p) * (1 / (2 * r p)))
    have hn := (hr p hp).ne'
    field_simp
    nlinarith
  · intro p hp
    have hE := (heq p hp).2.2.1
    change partialU Q.domain (partialV Q.domain (fun p => Real.log (Omega p))) p =
      -(partialU Q.domain phi p * partialV Q.domain phi p) + Λ/2 * Real.exp (Real.log (Omega p))
    rw [Real.exp_log (hpos p hp)]
    linarith
  · intro p hp
    have hE := (heq p hp).2.1
    change partialU Q.domain (partialV Q.domain r) p =
      Λ/2 * (Real.exp (Real.log (Omega p)) * r p)
    rw [Real.exp_log (hpos p hp)]
    linarith

/-- Graph node B0-HYP51#order45-existence (L.216-229): ordered frozen words
agree on a common derivative subdomain for two Ck representatives that agree there. -/
theorem word_eq_common {R S T : Set (ℝ × ℝ)} (hR : UniqueDiffOn ℝ R)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T) (hTR : T ⊆ R) (hTS : T ⊆ S)
    {N : ℕ} {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f R) (hg : ContDiffOn ℝ N g S)
    (he : EqOn f g T) (j : ℕ) (hj : j ≤ N) (w : Fin j → Bool) :
    EqOn (reg41Word R j w f) (reg41Word S j w g) T := by
  intro p hp
  rw [← iteratedFDerivWithin_dir_eq_reg41Word hR hf j hj w p (hTR hp),
    ← iteratedFDerivWithin_dir_eq_reg41Word hS hg j hj w p (hTS hp)]
  have hfj : ContDiffOn ℝ j f R := hf.of_le (by exact_mod_cast hj)
  have hgj : ContDiffOn ℝ j g S := hg.of_le (by exact_mod_cast hj)
  rw [← iteratedFDerivWithin_subset hTR hT hR hfj hp,
    ← iteratedFDerivWithin_subset hTS hT hS hgj hp,
    iteratedFDerivWithin_congr he hp j]

/-- Graph node B0-HYP51#order45-existence (L.216-220): regularity of all mixed
sources needs only the regularity and positivity clauses, not the equations. -/
theorem sources_regular {Q : Rectangle} {Λ : ℝ} {r ell phi : ℝ × ℝ → ℝ}
    (hP : ContDiffOn ℝ 3 phi Q.domain) (hL : ContDiffOn ℝ 3 ell Q.domain)
    (hR : ContDiffOn ℝ 4 r Q.domain) (hpos : ∀ p ∈ Q.domain, 0 < r p) :
    ContDiffOn ℝ 2 (G Q r phi) Q.domain ∧ ContDiffOn ℝ 2 (HL Q Λ ell phi) Q.domain ∧
    ContDiffOn ℝ 3 (HR Λ ell r) Q.domain := by
  have hr3 : ContDiffOn ℝ 3 r Q.domain := hR.of_le (by norm_num)
  have hpU := Calc.contDiffOn_partialU Q.unique (n := 2) hP
  have hrU := Calc.contDiffOn_partialU Q.unique (n := 2) hr3
  have hpV := Calc.contDiffOn_partialV Q.unique (n := 2) hP
  have hrV := Calc.contDiffOn_partialV Q.unique (n := 2) hr3
  refine ⟨?_,(hpU.mul hpV).neg.add (contDiffOn_const.mul ((hL.of_le (by norm_num)).exp)),
    contDiffOn_const.mul (hL.exp.mul hr3)⟩
  exact ((hrU.mul hpV |>.add (hrV.mul hpU)).mul
    (contDiffOn_const.div (contDiffOn_const.mul (hr3.of_le (by norm_num)))
      (fun p hp => mul_ne_zero (by norm_num) (hpos p hp).ne'))).neg

/-- Graph node B0-HYP51#order45-existence (L.210-229): the solved equations persist
to the closed edge for a REG41 extension. The only inputs are the landed REG41 input
solution, its continuous extension, and the C3/C4 regularity supplied by REG41. -/
theorem inputs_of_reg41_extension {n : ℕ} (hn : 1 ≤ n) {Λ uIn u1 V1 : ℝ} (hΛ : Λ < 0)
    (huI : uIn < u1) (hu0 : u1 < 0) (hVC : b0VC n Λ u1 < V1) (hV0 : V1 < 0)
    {Omega r phi Omega' r' phi' : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Omega r phi)
    (hOeq : EqOn Omega' Omega (toUV n '' regionII n Λ uIn))
    (hReq : EqOn r' r (toUV n '' regionII n Λ uIn))
    (hPeq : EqOn phi' phi (toUV n '' regionII n Λ uIn))
    (hrc : ContinuousOn r' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (hP : ContDiffOn ℝ 3 phi' (closedRectangle uIn u1 V1 huI hV0).domain)
    (hL : ContDiffOn ℝ 3 (fun p => Real.log (Omega' p)) (closedRectangle uIn u1 V1 huI hV0).domain)
    (hR : ContDiffOn ℝ 4 r' (closedRectangle uIn u1 V1 huI hV0).domain) :
    Inputs (closedRectangle uIn u1 V1 huI hV0) Λ r' (fun p => Real.log (Omega' p)) phi' := by
  let Q := closedRectangle uIn u1 V1 huI hV0
  let R := toUV n '' regionII n Λ uIn
  let T := Icc uIn u1 ×ˢ Ico V1 0
  let l := fun p => Real.log (Omega p)
  let l' := fun p => Real.log (Omega' p)
  have hTR : T ⊆ R := product_subset_regionII hn hΛ hu0 ⟨hVC,hV0⟩
  have hTQ : T ⊆ Q.domain := prod_mono subset_rfl Ico_subset_Icc_self
  have hTu : UniqueDiffOn ℝ T := (uniqueDiffOn_Icc huI).prod (uniqueDiffOn_Ico V1 0)
  have hRu : UniqueDiffOn ℝ R := (h.smoothSolution 3 (by norm_num)).2.1
  obtain ⟨hrs,hps,hls⟩ := reg41_smooth_inputs h
  have hpos : ∀ p ∈ Q.domain, 0 < r' p := by
    intro p hp
    apply reg41_radiusExtension_pos_strip hn hΛ h hrc hReq p
    have hu : p.1 < 0 := lt_of_le_of_lt hp.1.2 hu0
    have hmono := (b0VC_strictMonoOn hn hΛ).monotoneOn hu hu0 hp.1.2
    exact ⟨hp.1.1,hu,lt_of_le_of_lt hmono (lt_of_lt_of_le hVC hp.2.1),hp.2.2⟩
  have wp (j : ℕ) (hj : j ≤ 3) (w : Fin j → Bool) :=
    word_eq_common Q.unique hRu hTu hTQ hTR hP (hps 3) (hPeq.mono hTR) j hj w
  have wl (j : ℕ) (hj : j ≤ 3) (w : Fin j → Bool) :=
    word_eq_common Q.unique hRu hTu hTQ hTR hL (hls 3)
      (fun p hp => congrArg Real.log (hOeq (hTR hp))) j hj w
  have wr (j : ℕ) (hj : j ≤ 4) (w : Fin j → Bool) :=
    word_eq_common Q.unique hRu hTu hTQ hTR hR (hrs 4) (hReq.mono hTR) j hj w
  have hpU : EqOn (partialU Q.domain phi') (partialU R phi) T := by
    simpa only [reg41Word,reg41Partial_true] using wp 1 (by omega) (fun _ => true)
  have hpV : EqOn (partialV Q.domain phi') (partialV R phi) T := by
    simpa only [reg41Word,reg41Partial_false] using wp 1 (by omega) (fun _ => false)
  have hrU : EqOn (partialU Q.domain r') (partialU R r) T := by
    simpa only [reg41Word,reg41Partial_true] using wr 1 (by omega) (fun _ => true)
  have hrV : EqOn (partialV Q.domain r') (partialV R r) T := by
    simpa only [reg41Word,reg41Partial_false] using wr 1 (by omega) (fun _ => false)
  have hpUV : EqOn (partialU Q.domain (partialV Q.domain phi')) (partialU R (partialV R phi)) T := by
    simpa [reg41Word,reg41Partial_true,reg41Partial_false,Fin.tail] using wp 2 (by omega) ![true,false]
  have hlUV : EqOn (partialU Q.domain (partialV Q.domain l')) (partialU R (partialV R l)) T := by
    simpa [reg41Word,reg41Partial_true,reg41Partial_false,Fin.tail] using wl 2 (by omega) ![true,false]
  have hrUV : EqOn (partialU Q.domain (partialV Q.domain r')) (partialU R (partialV R r)) T := by
    simpa [reg41Word,reg41Partial_true,reg41Partial_false,Fin.tail] using wr 2 (by omega) ![true,false]
  obtain ⟨_,_,_,_,_,hOp,he⟩ := h.smoothSolution 3 (by norm_num)
  have hEphi : EqOn (partialU Q.domain (partialV Q.domain phi')) (G Q r' phi') T := by
    intro p hp
    have hE := (he p (hTR hp)).1
    dsimp [G,numerator,v]
    rw [hpUV hp,hrU hp,hrV hp,hpU hp,hpV hp,hReq (hTR hp)]
    have hn := (hpos p (hTQ hp)).ne'
    rw [hReq (hTR hp)] at hn
    field_simp
    nlinarith
  have hEl : EqOn (partialU Q.domain (partialV Q.domain l')) (HL Q Λ l' phi') T := by
    intro p hp
    have hE := (he p (hTR hp)).2.2.1
    dsimp [HL,om,v,l']
    rw [hlUV hp,hpU hp,hpV hp,hOeq (hTR hp),Real.exp_log (hOp p (hTR hp))]
    linarith
  have hEr : EqOn (partialU Q.domain (partialV Q.domain r')) (HR Λ l' r') T := by
    intro p hp
    have hE := (he p (hTR hp)).2.1
    dsimp [HR,om,l']
    rw [hrUV hp,hOeq (hTR hp),Real.exp_log (hOp p (hTR hp)),hReq (hTR hp)]
    linarith
  have hcl : Q.domain ⊆ closure T := by
    rw [show closure T = Q.domain by
      dsimp [T,Q,Rectangle.domain,closedRectangle]
      rw [closure_prod_eq,closure_Icc,closure_Ico hV0.ne]]
  obtain ⟨hG,hHL,hHR⟩ := sources_regular hP hL hR hpos
  have hPc : ContinuousOn (partialU Q.domain (partialV Q.domain phi')) Q.domain :=
    (Calc.contDiffOn_partialU Q.unique (Calc.contDiffOn_partialV Q.unique hP)).continuousOn
  have hLc : ContinuousOn (partialU Q.domain (partialV Q.domain l')) Q.domain :=
    (Calc.contDiffOn_partialU Q.unique (Calc.contDiffOn_partialV Q.unique hL)).continuousOn
  have hRc : ContinuousOn (partialU Q.domain (partialV Q.domain r')) Q.domain :=
    (Calc.contDiffOn_partialU Q.unique (Calc.contDiffOn_partialV Q.unique hR)).continuousOn
  exact ⟨hP,hL,hR,hpos,hEphi.of_subset_closure hPc hG.continuousOn hTQ hcl,
    hEl.of_subset_closure hLc hHL.continuousOn hTQ hcl,
    hEr.of_subset_closure hRc hHR.continuousOn hTQ hcl⟩

/-- Graph node B0-HYP51#order45-existence (L.216-229): the landed REG41
extension satisfies every local hypothesis of the order45 argument, including the
closed-edge equations and positive radius; none of these is added as a premise. -/
theorem b0Hyp51_reg41Inputs {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Omega r phi : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Omega r phi) :
    ∃ Omega' r' phi' : ℝ × ℝ → ℝ,
      EqOn Omega' Omega (toUV n '' regionII n Λ uIn) ∧
      EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      EqOn phi' phi (toUV n '' regionII n Λ uIn) ∧
      (∀ p ∈ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn, 0 < Omega' p) ∧
      ConeInputs n Λ uIn r' (fun p => Real.log (Omega' p)) phi' := by
  obtain ⟨Omega',r',phi',hOeq,hReq,hPeq,_,hrc,_,hpos,hreg⟩ := b0Reg41 hn hΛ h
  have hposD : ∀ p ∈ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn, 0 < Omega' p := by
    intro p hp
    rcases hp with hp | hp
    · rw [hOeq hp]
      exact (h.smoothSolution 3 (by norm_num)).2.2.2.2.2.1 p hp
    · exact hpos p hp
  refine ⟨Omega',r',phi',hOeq,hReq,hPeq,hposD,?_⟩
  intro u1 huI hu0 V1 hVC hV0
  obtain ⟨hP,hL,hR,_⟩ := hreg u1 hu0 V1 ⟨hVC,hV0⟩
  exact inputs_of_reg41_extension (by omega) hΛ huI hu0 hVC hV0 h hOeq hReq hPeq hrc hP hL hR

/-- All four top-order u-slice derivatives on the cone, with the differentiated
mixed sources. -/
def ConeOrder45 (uIn : ℝ) (huIn : uIn < 0) (Λ : ℝ) (r ell phi : ℝ × ℝ → ℝ) : Prop :=
  let Q := coneRectangle uIn huIn
  ∀ u ∈ Ico uIn 0,
    HasDerivWithinAt (fun s => v Q 3 phi (s,0)) (v Q 2 (G Q r phi) (u,0)) (Ico uIn 0) u ∧
    HasDerivWithinAt (fun s => v Q 3 ell (s,0)) (v Q 2 (HL Q Λ ell phi) (u,0)) (Ico uIn 0) u ∧
    HasDerivWithinAt (fun s => v Q 3 r (s,0)) (v Q 2 (HR Λ ell r) (u,0)) (Ico uIn 0) u ∧
    HasDerivWithinAt (fun s => v Q 4 r (s,0)) (v Q 3 (HR Λ ell r) (u,0)) (Ico uIn 0) u

/-- Graph node B0-HYP51#order45-existence, actual
background application: REG41 produces extensions whose canonical derivative jets
satisfy F1-F5 and all Omega-bar identities and whose four top mixed derivatives exist.
There is no premise asserting a formula, top derivative, positivity, or extra regularity. -/
theorem b0Hyp51_order45Background {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    (huIn : uIn < 0) {Omega r phi : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Omega r phi) :
    ∃ Omega' r' phi' : ℝ × ℝ → ℝ,
      EqOn Omega' Omega (toUV n '' regionII n Λ uIn) ∧
      EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      EqOn phi' phi (toUV n '' regionII n Λ uIn) ∧
      (actualJet (coneRectangle uIn huIn) r' (fun p => Real.log (Omega' p)) phi'
        (fun u => (u,0))).Formulas Λ uIn ∧
      ConeOrder45 uIn huIn Λ r' (fun p => Real.log (Omega' p)) phi' := by
  obtain ⟨Omega',r',phi',hO,hR,hP,_,hCI⟩ := b0Hyp51_reg41Inputs hn hΛ h
  exact ⟨Omega',r',phi',hO,hR,hP,b0Hyp51_order45ConeFormulas hΛ huIn hCI,
    (b0Hyp51_order45Cone hΛ huIn hCI).2⟩

/-- Graph node B0-HYP51#order45-existence (L.221-229): locality of a frozen
coordinate partial on arbitrary locally equal domains. -/
theorem partial_domain_eventually {S T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (he : S =ᶠ[𝓝 p] T) {f g : ℝ × ℝ → ℝ} (hfg : f =ᶠ[𝓝 p] g) (b : Bool) :
    reg41Partial b S f =ᶠ[𝓝 p] reg41Partial b T g := by
  have hfg' : f =ᶠ[𝓝[univ] p] g := by simpa only [nhdsWithin_univ] using hfg
  have h1 := hfg'.fderivWithin' (𝕜 := ℝ) (subset_univ S)
  have h2 := fderivWithin_eventually_congr_set (𝕜 := ℝ) (f := g) he
  simp only [nhdsWithin_univ] at h1
  filter_upwards [h1,h2] with q hq1 hq2
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (reg41Dir b)) (hq1.trans hq2)

/-- Graph node B0-HYP51#order45-existence (L.221-229): locality of all frozen
pure V words, on arbitrary locally equal domains. -/
theorem pure_domain_eventually {S T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (he : S =ᶠ[𝓝 p] T) (j : ℕ) {f g : ℝ × ℝ → ℝ} (hfg : f =ᶠ[𝓝 p] g) :
    (partialV S)^[j] f =ᶠ[𝓝 p] (partialV T)^[j] g := by
  induction j with
  | zero => exact hfg
  | succ j ih =>
    simpa only [Function.iterate_succ_apply',reg41Partial_false] using
      partial_domain_eventually he ih false

/-- Graph node B0-HYP51#order45-existence (L.216-229): the actual background
domain and the auxiliary half strip agree locally at every point of C0minus. -/
theorem background_domain_local {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    (huIn : uIn < 0) {u : ℝ} (hu : u ∈ Ico uIn 0) :
    (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) =ᶠ[𝓝 (u,0)]
      (coneRectangle uIn huIn).domain := by
  obtain ⟨u1,huu1,hu10⟩ := exists_between hu.2
  have huI : uIn < u1 := lt_of_le_of_lt hu.1 huu1
  have hVC : b0VC n Λ u1 < 0 := b0Vchart_neg (b0vC_neg n hΛ hu10)
  obtain ⟨V1,hVV1,hV10⟩ := exists_between hVC
  have hsub : (closedRectangle uIn u1 V1 huI hV10).domain ⊆
      toUV n '' regionII n Λ uIn ∪ coneC0minus uIn := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2 with hv | hv
    · exact Or.inl (product_subset_regionII hn hΛ hu10 ⟨hVV1,hV10⟩ ⟨hp.1,hp.2.1,hv⟩)
    · exact Or.inr ⟨hp.1.1,lt_of_le_of_lt hp.1.2 hu10,hv⟩
  have he : (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) =ᶠ[𝓝 (u,0)]
      (closedRectangle uIn u1 V1 huI hV10).domain := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,0), p.1 < u1 :=
      continuousAt_fst.eventually_lt continuousAt_const huu1
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,0), V1 < p.2 :=
      continuousAt_const.eventually_lt continuousAt_snd hV10
    filter_upwards [h1,h2] with p hp1 hp2
    apply propext
    constructor
    · intro hp
      have hb : uIn ≤ p.1 ∧ p.2 ≤ 0 := by
        rcases hp with hp | hp
        · have hi := (reg41_region_iff hn hΛ).1 hp; exact ⟨hi.1,hi.2.2.2.le⟩
        · exact ⟨hp.1,hp.2.2.le⟩
      exact ⟨⟨hb.1,hp1.le⟩,hp2.le,hb.2⟩
    · exact fun hp => hsub hp
  exact he.trans (cone_local_domain huIn hu10 huI hV10 huu1)

/-- Graph node B0-HYP51#order45-existence (L.211-213): the local sources agree
with the already-landed REG41 sources, using the actual background derivative domain. -/
theorem sources_domain_eventually {S : Set (ℝ × ℝ)} {T : Rectangle} {p : ℝ × ℝ}
    (he : S =ᶠ[𝓝 p] T.domain) (Λ : ℝ) (r ell phi : ℝ × ℝ → ℝ) :
    reg41G S r phi =ᶠ[𝓝 p] G T r phi ∧
    reg41HL S Λ ell phi =ᶠ[𝓝 p] HL T Λ ell phi := by
  have hru := partial_domain_eventually he (EventuallyEq.rfl (f := r)) true
  have hpu := partial_domain_eventually he (EventuallyEq.rfl (f := phi)) true
  have hrv := partial_domain_eventually he (EventuallyEq.rfl (f := r)) false
  have hpv := partial_domain_eventually he (EventuallyEq.rfl (f := phi)) false
  simp only [reg41Partial_true,reg41Partial_false] at hru hpu hrv hpv
  constructor
  · filter_upwards [hru,hpu,hrv,hpv] with q h1 h2 h3 h4
    simp only [reg41G,G,numerator,v,Function.iterate_one,h1,h2,h3,h4]
    ring
  · filter_upwards [hpu,hpv] with q h1 h2
    simp only [reg41HL,HL,om,v,Function.iterate_one,h1,h2]

/-- The four order45 identities using precisely the frozen partialV on the actual
background domain Region II union C0minus and the landed REG41 mixed sources
. The outer u derivatives are the slice derivatives of. -/
def OriginalOrder45 (n : ℕ) (Λ uIn : ℝ) (r ell phi : ℝ × ℝ → ℝ) : Prop :=
  let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
  ∀ u ∈ Ico uIn 0,
    HasDerivWithinAt (fun s => (partialV D)^[3] phi (s,0))
      ((partialV D)^[2] (reg41G D r phi) (u,0)) (Ico uIn 0) u ∧
    HasDerivWithinAt (fun s => (partialV D)^[3] ell (s,0))
      ((partialV D)^[2] (reg41HL D Λ ell phi) (u,0)) (Ico uIn 0) u ∧
    HasDerivWithinAt (fun s => (partialV D)^[3] r (s,0))
      ((partialV D)^[2] (reg41HR Λ ell r) (u,0)) (Ico uIn 0) u ∧
    HasDerivWithinAt (fun s => (partialV D)^[4] r (s,0))
      ((partialV D)^[3] (reg41HR Λ ell r) (u,0)) (Ico uIn 0) u

/-- Graph node B0-HYP51#order45-existence (L.221-229): the full cone identities
hold with the actual background derivative domain, not just an auxiliary rectangle. -/
theorem original_order45 {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    (huIn : uIn < 0) {r ell phi : ℝ × ℝ → ℝ} (h : ConeInputs n Λ uIn r ell phi) :
    OriginalOrder45 n Λ uIn r ell phi := by
  intro u hu
  let D := toUV n '' regionII n Λ uIn ∪ coneC0minus uIn
  let Q := coneRectangle uIn huIn
  have he : D =ᶠ[𝓝 (u,0)] Q.domain := background_domain_local hn hΛ huIn hu
  have hv (j : ℕ) (f : ℝ × ℝ → ℝ) :
      (fun s => (partialV D)^[j] f (s,0)) =ᶠ[𝓝 u] (fun s => v Q j f (s,0)) :=
    (pure_domain_eventually he j (EventuallyEq.rfl (f := f))).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)
  have hs := sources_domain_eventually he Λ r ell phi
  have hg := (pure_domain_eventually he 2 hs.1).self_of_nhds
  have hl := (pure_domain_eventually he 2 hs.2).self_of_nhds
  have hr2 := (pure_domain_eventually he 2 (EventuallyEq.rfl (f := reg41HR Λ ell r))).self_of_nhds
  have hr3 := (pure_domain_eventually he 3 (EventuallyEq.rfl (f := reg41HR Λ ell r))).self_of_nhds
  obtain ⟨hp,hL,hR3,hR4⟩ := (b0Hyp51_order45Cone hΛ huIn h).2 u hu
  rw [show v Q 2 (G Q r phi) (u,0) = _ from hg.symm] at hp
  rw [show v Q 2 (HL Q Λ ell phi) (u,0) = _ from hl.symm] at hL
  rw [show v Q 2 (HR Λ ell r) (u,0) = _ from hr2.symm] at hR3
  rw [show v Q 3 (HR Λ ell r) (u,0) = _ from hr3.symm] at hR4
  exact ⟨hp.congr_of_eventuallyEq ((hv 3 phi).filter_mono nhdsWithin_le_nhds) (hv 3 phi).self_of_nhds,
    hL.congr_of_eventuallyEq ((hv 3 ell).filter_mono nhdsWithin_le_nhds) (hv 3 ell).self_of_nhds,
    hR3.congr_of_eventuallyEq ((hv 3 r).filter_mono nhdsWithin_le_nhds) (hv 3 r).self_of_nhds,
    hR4.congr_of_eventuallyEq ((hv 4 r).filter_mono nhdsWithin_le_nhds) (hv 4 r).self_of_nhds⟩

/-- Canonical derivative jet on a specified frozen derivative domain D, with u slices
within I. All entries are actual derivatives;
the lapse is exp ell, the positive parametrization with logarithm ell. -/
noncomputable def actualJetOn (D : Set (ℝ × ℝ)) (I : Set ℝ) (r ell phi : ℝ × ℝ → ℝ)
    (gamma : ℝ → ℝ × ℝ) : C0Jet where
  r := fun u => r (gamma u)
  rU := fun u => partialU D r (gamma u)
  rV := fun u => (partialV D)^[1] r (gamma u)
  rVV := fun u => (partialV D)^[2] r (gamma u)
  rVVV := fun u => (partialV D)^[3] r (gamma u)
  rUV := fun u => partialU D ((partialV D)^[1] r) (gamma u)
  rUVV := fun u => partialU D ((partialV D)^[2] r) (gamma u)
  rUVVV := fun u => partialU D ((partialV D)^[3] r) (gamma u)
  rUVVVV := fun u => derivWithin (fun s => (partialV D)^[4] r (s,(gamma u).2)) I (gamma u).1
  phiU := fun u => partialU D phi (gamma u)
  phiV := fun u => (partialV D)^[1] phi (gamma u)
  phiVV := fun u => (partialV D)^[2] phi (gamma u)
  phiVVV := fun u => (partialV D)^[3] phi (gamma u)
  phiUV := fun u => partialU D ((partialV D)^[1] phi) (gamma u)
  phiUVV := fun u => partialU D ((partialV D)^[2] phi) (gamma u)
  phiUVVV := fun u => derivWithin (fun s => (partialV D)^[3] phi (s,(gamma u).2)) I (gamma u).1
  ellV := fun u => (partialV D)^[1] ell (gamma u)
  ellVV := fun u => (partialV D)^[2] ell (gamma u)
  ellVVV := fun u => (partialV D)^[3] ell (gamma u)
  ellUVV := fun u => partialU D ((partialV D)^[2] ell) (gamma u)
  ellUVVV := fun u => derivWithin (fun s => (partialV D)^[3] ell (s,(gamma u).2)) I (gamma u).1
  Om := fun u => om ell (gamma u)
  OmV := fun u => (partialV D)^[1] (om ell) (gamma u)
  OmVV := fun u => (partialV D)^[2] (om ell) (gamma u)
  OmVVV := fun u => (partialV D)^[3] (om ell) (gamma u)

/-- Graph node B0-HYP51#order45-existence (L.221-248): every entry of the actual
jet transfers to a locally equal derivative domain. -/
theorem actualJetOn_eq {D : Set (ℝ × ℝ)} {Q : Rectangle} {p : ℝ × ℝ}
    (he : D =ᶠ[𝓝 p] Q.domain) (r ell phi : ℝ × ℝ → ℝ) :
    actualJetOn D Q.I r ell phi (fun _ => p) = actualJet Q r ell phi (fun _ => p) := by
  have hv (j : ℕ) (f : ℝ × ℝ → ℝ) :=
    (pure_domain_eventually he j (EventuallyEq.rfl (f := f))).self_of_nhds
  have hu (j : ℕ) (f : ℝ × ℝ → ℝ) :=
    (partial_domain_eventually he (pure_domain_eventually he j (EventuallyEq.rfl (f := f))) true).self_of_nhds
  simp only [reg41Partial_true] at hu
  have hd (j : ℕ) (f : ℝ × ℝ → ℝ) :
      derivWithin (fun s => (partialV D)^[j] f (s,p.2)) Q.I p.1 =
        derivWithin (fun s => v Q j f (s,p.2)) Q.I p.1 :=
    ((pure_domain_eventually he j (EventuallyEq.rfl (f := f))).comp_tendsto
      (continuousAt_id.prodMk continuousAt_const)).derivWithin_eq_of_nhds
  have hu0 (f : ℝ × ℝ → ℝ) : partialU D f p = partialU Q.domain f p := hu 0 f
  simp only [actualJetOn,actualJet,jet,hv,hu,hd,hu0,v]

/-- Graph node B0-HYP51#order45-existence (F1-F5, L.244-248): all formulas for
the actual background-domain jet, with no auxiliary domain left in the conclusion. -/
theorem original_formulas {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    (huIn : uIn < 0) {r ell phi : ℝ × ℝ → ℝ} (h : ConeInputs n Λ uIn r ell phi) :
    (actualJetOn (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) (Ico uIn 0)
      r ell phi (fun u => (u,0))).Formulas Λ uIn := by
  have hF := b0Hyp51_order45ConeFormulas hΛ huIn h
  have hpoint : ∀ u ∈ Ico uIn 0,
      FormulasAt (actualJetOn (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) (Ico uIn 0)
        r ell phi (fun u => (u,0))) Λ u := by
    intro u hu
    have hh : FormulasAt (actualJet (coneRectangle uIn huIn) r ell phi (fun _ => (u,0))) Λ u :=
      ⟨hF.f1 u hu,hF.f2 u hu,hF.f3 u hu,hF.f4 u hu,hF.f5 u hu,
        hF.omV u hu,hF.omVV u hu,hF.omVVV u hu⟩
    rw [← actualJetOn_eq (background_domain_local hn hΛ huIn hu) r ell phi] at hh
    exact hh
  constructor <;> intro u hu <;>
    obtain ⟨a,b,c,d,e,f,g,hh⟩ := hpoint u hu <;> assumption

/-- Graph node B0-HYP51#order45-existence, full
background discharge from REG41: existence of the four mixed derivatives on C0minus,
their differentiated-source identities, F1-F5 and the three Omega-bar identities, all
using frozen derivatives within Region II union C0minus and u-slice derivatives at
the top orders. Positivity and closed-edge equations are proved, not assumed. -/
theorem b0Hyp51_order45 {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    (huIn : uIn < 0) {Omega r phi : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Omega r phi) :
    ∃ Omega' r' phi' : ℝ × ℝ → ℝ,
      EqOn Omega' Omega (toUV n '' regionII n Λ uIn) ∧
      EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      EqOn phi' phi (toUV n '' regionII n Λ uIn) ∧
      (∀ p ∈ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn, 0 < Omega' p) ∧
      OriginalOrder45 n Λ uIn r' (fun p => Real.log (Omega' p)) phi' ∧
      (actualJetOn (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) (Ico uIn 0)
        r' (fun p => Real.log (Omega' p)) phi' (fun u => (u,0))).Formulas Λ uIn := by
  obtain ⟨Omega',r',phi',hO,hR,hP,hpos,hCI⟩ := b0Hyp51_reg41Inputs hn hΛ h
  exact ⟨Omega',r',phi',hO,hR,hP,hpos,original_order45 (by omega) hΛ huIn hCI,
    original_formulas (by omega) hΛ huIn hCI⟩

/-- Graph node B0-HYP51#order45-existence (L.244-248): for an existing positive
squared lapse, every Omega entry of the canonical jet is its actual frozen derivative,
not merely a derivative of a different exp-log representative. -/
theorem omega_entries_log {D : Set (ℝ × ℝ)} (I : Set ℝ)
    {Omega r phi : ℝ × ℝ → ℝ} (hpos : ∀ p ∈ D, 0 < Omega p)
    (gamma : ℝ → ℝ × ℝ) {u : ℝ} (hp : gamma u ∈ D) :
    (actualJetOn D I r (fun p => Real.log (Omega p)) phi gamma).Om u = Omega (gamma u) ∧
    (actualJetOn D I r (fun p => Real.log (Omega p)) phi gamma).OmV u = partialV D Omega (gamma u) ∧
    (actualJetOn D I r (fun p => Real.log (Omega p)) phi gamma).OmVV u = (partialV D)^[2] Omega (gamma u) ∧
    (actualJetOn D I r (fun p => Real.log (Omega p)) phi gamma).OmVVV u = (partialV D)^[3] Omega (gamma u) := by
  have he : EqOn (om (fun p => Real.log (Omega p))) Omega D :=
    fun p hp => Real.exp_log (hpos p hp)
  exact ⟨he hp,Calc.iterate_partialV_congr 1 he hp,
    Calc.iterate_partialV_congr 2 he hp,Calc.iterate_partialV_congr 3 he hp⟩

end CriticalCollapse.B0.Hyp51
