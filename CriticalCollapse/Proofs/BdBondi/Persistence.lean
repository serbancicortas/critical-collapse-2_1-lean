module

public import CriticalCollapse.Proofs.Gt06b.GT06
public import CriticalCollapse.Proofs.YClass.Defs
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.Gt05b.GaugeInterval

@[expose] public section

namespace CriticalCollapse.BdBondi

open Set

/-- The part of Delta(0,a) present in the development,. For P-open this is Delta_p; for P-closed it is the closed triangle.
All differential operators below retain the original development domain D. -/
def lowerRegion (a : ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ a ∧ p ∈ D}

/-- The source bounds (K),, on a named region.
This carrier records exactly the scalar sum bound and the three two-sided
positive geometry bounds; it contains no derivative conclusion of P-1. -/
structure LowerBounds (K : ℝ) (S D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop where
  scalar : ∀ p ∈ S, |partialU D φ p| + |partialV D φ p| ≤ K
  lapseLower : ∀ p ∈ S, K⁻¹ ≤ Ω2 p
  lapseUpper : ∀ p ∈ S, Ω2 p ≤ K
  radiusVLower : ∀ p ∈ S, K⁻¹ ≤ partialV D r p
  radiusVUpper : ∀ p ∈ S, partialV D r p ≤ K
  radiusULower : ∀ p ∈ S, K⁻¹ ≤ -partialU D r p
  radiusUUpper : ∀ p ∈ S, -partialU D r p ≤ K

/-- Graph node CTX-PERS#P1:
a within-domain u partial controls differences along a contained horizontal segment. -/
theorem ctxPersP1_horizontal {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {x y v B : ℝ} (hxy : x ≤ y)
    (hseg : ∀ s ∈ Icc x y, (s,v) ∈ D) (hf : DifferentiableOn ℝ f D)
    (hb : ∀ s ∈ Icc x y, |partialU D f (s,v)| ≤ B) :
    |f (y,v) - f (x,v)| ≤ B * (y-x) := by
  have hd : ∀ s ∈ Icc x y, HasDerivWithinAt (fun s => f (s,v))
      (partialU D f (s,v)) (Icc x y) s := by
    intro s hs
    have hp : HasDerivWithinAt (fun s : ℝ => ((s,v) : ℝ × ℝ)) (1,0) (Icc x y) s := by
      simpa using ((hasDerivAt_id s).prodMk (hasDerivAt_const s v)).hasDerivWithinAt
    exact (hf (s,v) (hseg s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hp hseg
  have hm := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs)
    (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hm

/-- Graph node CTX-PERS#P1:
a within-domain v partial controls differences along a contained vertical segment. -/
theorem ctxPersP1_vertical {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {x y u B : ℝ} (hxy : x ≤ y)
    (hseg : ∀ s ∈ Icc x y, (u,s) ∈ D) (hf : DifferentiableOn ℝ f D)
    (hb : ∀ s ∈ Icc x y, |partialV D f (u,s)| ≤ B) :
    |f (u,y) - f (u,x)| ≤ B * (y-x) := by
  have hd : ∀ s ∈ Icc x y, HasDerivWithinAt (fun s => f (u,s))
      (partialV D f (u,s)) (Icc x y) s := by
    intro s hs
    have hp : HasDerivWithinAt (fun s : ℝ => ((u,s) : ℝ × ℝ)) (0,1) (Icc x y) s := by
      simpa using ((hasDerivAt_const s u).prodMk (hasDerivAt_id s)).hasDerivWithinAt
    exact (hf (u,s) (hseg s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hp hseg
  have hm := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs)
    (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using hm

/-- Graph node CTX-PERS#P1, GT-06 input:
the initial-cone v derivative of omega is v times the scalar derivative squared. -/
theorem ctxPersP1_coneLogLapse {k : ℕ} {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R d D Ω2 r φ) {v : ℝ} (hv : v ∈ Icc 0 (2*R)) :
    partialV D (fun p => Real.log (Ω2 p)) (0,v) =
      v * (partialV D φ (0,v)) ^ 2 := by
  have hs := hdev.2.2.2.2.2.1
  have hp : (0,v) ∈ D := hdev.2.2.2.2.1 ⟨rfl,hv⟩
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hs.2.2.1.of_le (by
    exact_mod_cast (show 1 ≤ k by have := hs.1; omega))
  have ht := Gt06b.gt06_partialV_eq_derivWithin_trace
    (uniqueDiffOn_Icc (by linarith [hdev.1]) v hv) hΩ1 hv
    (fun s hs => hdev.2.2.2.2.1 ⟨rfl,hs⟩)
  have he := Gt06b.gt06_coneOmegaDerivative hdev hv
  have hφ := Gt06b.gt06_coneScalarDerivative hdev hv
  rw [GT03.partialV_log (hs.2.1 _ hp) (hΩ1.differentiableOn one_ne_zero _ hp)
    (hs.2.2.2.2.2.1 _ hp).ne', ht, he, hφ]
  field_simp [(hs.2.2.2.2.2.1 _ hp).ne']
  ring

/-- Graph node CTX-PERS#P1:
the source forcing of the mixed log-lapse derivative is uniformly bounded. -/
theorem ctxPersP1_mixedLogLapse {Λ K : ℝ} {D S : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hb : LowerBounds K S D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) (hpD : p ∈ D) :
    |partialU D (partialV D (fun p => Real.log (Ω2 p))) p| ≤
      K^2 + |Λ| * K / 2 := by
  have hK : 0 ≤ K := (hs.2.2.2.2.2.1 p hpD).le.trans (hb.lapseUpper p hp)
  have hφ := hb.scalar p hp
  have hu : |partialU D φ p| ≤ K := by linarith [abs_nonneg (partialV D φ p)]
  have hv : |partialV D φ p| ≤ K := by linarith [abs_nonneg (partialU D φ p)]
  have he := (hs.2.2.2.2.2.2 p hpD).2.2.1
  have heq : partialU D (partialV D (fun p => Real.log (Ω2 p))) p =
      -(partialU D φ p * partialV D φ p) + Λ * Ω2 p / 2 := by linarith
  rw [heq]
  have hprod : |partialU D φ p * partialV D φ p| ≤ K*K := by
    rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) hK
  have hΛ : |Λ * Ω2 p / 2| ≤ |Λ| * K / 2 := by
    rw [abs_div,abs_mul,abs_of_pos (hs.2.2.2.2.2.1 p hpD)]
    norm_num
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb.lapseUpper p hp) (abs_nonneg Λ)) (by norm_num)
  have ht := abs_add_le (-(partialU D φ p * partialV D φ p)) (Λ * Ω2 p / 2)
  rw [abs_neg] at ht
  nlinarith

/-- Graph node CTX-PERS#P1:
the source lower region is closed under the past segments used in P-1. -/
theorem ctxPersP1_past {k : ℕ} {Λ R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R d D Ω2 r φ)
    {p q : ℝ × ℝ} (hp : p ∈ lowerRegion a D)
    (hq0 : 0 ≤ q.1) (hq12 : q.1 ≤ q.2) (hqu : q.1 ≤ p.1) (hqv : q.2 ≤ p.2) :
    q ∈ lowerRegion a D := by
  have hpT := hdev.2.1 hp.2.2.2
  exact ⟨hq0,hq12,hqv.trans hp.2.2.1,
    hdev.2.2.2.1 p hp.2.2.2 q ⟨hq0,hq12,hqv.trans hpT.2.2⟩ hqu hqv⟩

/-- Explicit common log-lapse bound in CT P-1,.
It depends only on K, triangle size a, and the absolute cosmological constant L;
the data norm M is unnecessary for this lower-order estimate under (K). -/
noncomputable def lapseBound (K a L : ℝ) : ℝ := a*K^2 + 2*a*(K^2 + L*K/2)

/-- Graph node CTX-PERS#P1:
both first log-lapse derivatives have an explicit uniform lower-order bound
on the entire part of the triangle present in the development. -/
theorem ctxPersP1_logLapse_bounds {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ lowerRegion a D) :
    |partialV D (fun p => Real.log (Ω2 p)) p| ≤ lapseBound K a |Λ| ∧
    |partialU D (fun p => Real.log (Ω2 p)) p| ≤ lapseBound K a |Λ| := by
  let ω := fun p => Real.log (Ω2 p)
  let B := K^2 + |Λ| *K/2
  have hs := hdev.2.2.2.2.2.1
  have hK : 0 < K := (hs.2.2.2.2.2.1 p hp.2.2.2).trans_le (hb.lapseUpper p hp)
  have ha : 0 ≤ a := hp.1.trans (hp.2.1.trans hp.2.2.1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hω : ContDiffOn ℝ 2 ω D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have dωV : DifferentiableOn ℝ (partialV D ω) D :=
    (Calc.contDiffOn_partialV hs.2.1 hω).differentiableOn one_ne_zero
  have dωU : DifferentiableOn ℝ (partialU D ω) D :=
    (Calc.contDiffOn_partialU hs.2.1 hω).differentiableOn one_ne_zero
  have hV : ∀ q ∈ lowerRegion a D, |partialV D ω q| ≤ a*K^2+a*B := by
    intro q hq
    have hseg : ∀ s ∈ Icc 0 q.1, (s,q.2) ∈ lowerRegion a D := by
      intro s hss
      exact ctxPersP1_past hdev hq hss.1 (hss.2.trans hq.2.1) hss.2 le_rfl
    have hm := ctxPersP1_horizontal (B := B) hq.1 (fun s hss => (hseg s hss).2.2.2) dωV
      (fun s hss => ctxPersP1_mixedLogLapse hs hb (hseg s hss) (hseg s hss).2.2.2)
    have hq0 := hseg 0 (left_mem_Icc.mpr hq.1)
    have hqT := hdev.2.1 hq.2.2.2
    have he := ctxPersP1_coneLogLapse hdev (show q.2 ∈ Icc 0 (2*R) from
      ⟨hq.1.trans hq.2.1,hqT.2.2⟩)
    have hφV : |partialV D φ (0,q.2)| ≤ K := by
      have hh := hb.scalar (0,q.2) hq0
      linarith [abs_nonneg (partialU D φ (0,q.2))]
    have hcone : |partialV D ω (0,q.2)| ≤ a*K^2 := by
      change |partialV D (fun p => Real.log (Ω2 p)) (0,q.2)| ≤ _
      rw [he,abs_mul,abs_of_nonneg (hq.1.trans hq.2.1),abs_pow]
      exact mul_le_mul hq.2.2.1 (pow_le_pow_left₀ (abs_nonneg _) hφV 2)
        (by positivity) ha
    have hlen : B*(q.1-0) ≤ a*B := by
      have hh := mul_le_mul_of_nonneg_left (hq.2.1.trans hq.2.2.1) hB
      nlinarith
    have ht := abs_sub_abs_le_abs_sub (partialV D ω q) (partialV D ω (0,q.2))
    change |partialV D ω q - partialV D ω (0,q.2)| ≤ B * (q.1-0) at hm
    linarith
  have hVp := hV p hp
  constructor
  · dsimp [lapseBound]
    dsimp [B] at hVp hB
    nlinarith
  · have hΓ : (p.1,p.1) ∈ lowerRegion a D :=
      ctxPersP1_past hdev hp hp.1 le_rfl le_rfl hp.2.1
    have hpar := (BPIds2.gt04_ray_of_isDevelopment hdev hΓ.2.2.2).1
    change partialV D ω (p.1,p.1) - partialU D ω (p.1,p.1) = 0 at hpar
    have hcentre : |partialU D ω (p.1,p.1)| ≤ a*K^2+a*B := by
      rw [show partialU D ω (p.1,p.1) = partialV D ω (p.1,p.1) by linarith]
      exact hV _ hΓ
    have hseg : ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ lowerRegion a D := by
      intro s hss
      exact ctxPersP1_past hdev hp hp.1 hss.1 le_rfl hss.2
    have hm := ctxPersP1_vertical (B := B) hp.2.1 (fun s hss => (hseg s hss).2.2.2) dωU
      (fun s hss => by
        rw [Calc.partialV_partialU_comm hs.2.1
          (fun q hq => DoubleNull.mem_closure_interior_of_isDevelopment hdev hq) hω
          (hseg s hss).2.2.2]
        exact ctxPersP1_mixedLogLapse hs hb (hseg s hss) (hseg s hss).2.2.2)
    have hlen : B*(p.2-p.1) ≤ a*B := by
      have hh := mul_le_mul_of_nonneg_left (show p.2-p.1 ≤ a by linarith [hp.2.2.1,hp.1]) hB
      nlinarith
    have ht := abs_sub_abs_le_abs_sub (partialU D ω p) (partialU D ω (p.1,p.1))
    change |partialU D ω p| ≤ _
    change |partialU D ω (p.1,p.2) - partialU D ω (p.1,p.1)| ≤ _ at hm
    change |partialU D ω p - partialU D ω (p.1,p.1)| ≤ _ at hm
    dsimp [lapseBound]
    dsimp [B] at hcentre hm hlen
    linarith

/-- Graph node CTX-PERS#P1 (673):
the two-sided positive first-radius bounds in (K) bound their absolute values. -/
theorem ctxPersP1_radiusFirst_bounds {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ lowerRegion a D) :
    |partialU D r p| ≤ K ∧ |partialV D r p| ≤ K := by
  have hs := hdev.2.2.2.2.2.1
  have hK : 0 < K := (hs.2.2.2.2.2.1 p hp.2.2.2).trans_le (hb.lapseUpper p hp)
  have hv : 0 ≤ partialV D r p := (inv_pos.mpr hK).le.trans (hb.radiusVLower p hp)
  have hu : partialU D r p ≤ 0 := by
    have hh := (inv_pos.mpr hK).le.trans (hb.radiusULower p hp)
    linarith
  exact ⟨by rw [abs_of_nonpos hu]; exact hb.radiusUUpper p hp,
    by rw [abs_of_nonneg hv]; exact hb.radiusVUpper p hp⟩

/-- Graph node CTX-PERS#P1:
the radius itself is bounded by a K, by integration from its zero centre value. -/
theorem ctxPersP1_radius_bound {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ lowerRegion a D) : |r p| ≤ a*K := by
  have hs := hdev.2.2.2.2.2.1
  have hK : 0 ≤ K := (hs.2.2.2.2.2.1 p hp.2.2.2).le.trans (hb.lapseUpper p hp)
  have hseg : ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ lowerRegion a D := by
    intro s hss
    exact ctxPersP1_past hdev hp hp.1 hss.1 le_rfl hss.2
  have hm := ctxPersP1_vertical hp.2.1 (fun s hss => (hseg s hss).2.2.2)
    (hs.2.2.2.1.differentiableOn (by norm_num))
    (fun s hss => (ctxPersP1_radiusFirst_bounds hdev hb (hseg s hss)).2)
  have hc : r (p.1,p.1) = 0 :=
    (hdev.2.2.2.2.2.2.1 _ (hseg p.1 (left_mem_Icc.mpr hp.2.1)).2.2.2).2.mpr rfl
  change |r p - r (p.1,p.1)| ≤ K*(p.2-p.1) at hm
  rw [hc,sub_zero] at hm
  have hh := mul_le_mul_of_nonneg_left (show p.2-p.1 ≤ a by linarith [hp.1,hp.2.2.1]) hK
  nlinarith

/-- The explicit P-1 geometry constant,.
The second-radius norm here sums all four ordered null second partials, so it
also controls the usual maximum norm. All parameters precede the solution. -/
noncomputable def geometryBound (K a L : ℝ) : ℝ :=
  2*lapseBound K a L + 2*(lapseBound K a L*K+a*K^3) + L*a*K^2

/-- Graph node CTX-PERS#P1:
the complete lower-order geometry bound on both the punctured and closed
triangle carriers, under exactly the source development and (K) assumptions.
The explicit constant is uniform in the solution, data and data norm M. -/
theorem ctxPersP1_geometry {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ lowerRegion a D) :
    |partialV D (fun p => Real.log (Ω2 p)) p| +
    |partialU D (fun p => Real.log (Ω2 p)) p| +
    (|partialU D (partialU D r) p| + |partialU D (partialV D r) p| +
      |partialV D (partialU D r) p| + |partialV D (partialV D r) p|) ≤
        geometryBound K a |Λ| := by
  let ω := fun p => Real.log (Ω2 p)
  let W := lapseBound K a |Λ|
  have hs := hdev.2.2.2.2.2.1
  have hK : 0 < K := (hs.2.2.2.2.2.1 p hp.2.2.2).trans_le (hb.lapseUpper p hp)
  have ha : 0 ≤ a := hp.1.trans (hp.2.1.trans hp.2.2.1)
  have hW : 0 ≤ W := by dsimp [W,lapseBound]; positivity
  have hw := ctxPersP1_logLapse_bounds hdev hb hp
  have hr := ctxPersP1_radiusFirst_bounds hdev hb hp
  have hr0 := ctxPersP1_radius_bound hdev hb hp
  have hφ := hb.scalar p hp
  have hφu : |partialU D φ p| ≤ K := by linarith [abs_nonneg (partialV D φ p)]
  have hφv : |partialV D φ p| ≤ K := by linarith [abs_nonneg (partialU D φ p)]
  have he := BPIds2.gt04_constraints_of_ray hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
    (hs.2.2.1.of_le (by norm_num)) hp.2.2.2 (hs.2.2.2.2.2.1 p hp.2.2.2)
    (hs.2.2.2.2.2.2 p hp.2.2.2).2.2.2.1 (hs.2.2.2.2.2.2 p hp.2.2.2).2.2.2.2
  have hbound : ∀ X Y Z : ℝ, |X| ≤ W → |Y| ≤ K → |Z| ≤ K →
      |X*Y-r p*Z^2| ≤ W*K+a*K^3 := by
    intro X Y Z hX hY hZ
    calc |X*Y-r p*Z^2| ≤ |X*Y|+|r p*Z^2| := abs_sub _ _
      _ = |X| *|Y|+|r p| *|Z|^2 := by rw [abs_mul,abs_mul,abs_pow]
      _ ≤ W*K+(a*K)*K^2 := add_le_add
        (mul_le_mul hX hY (abs_nonneg _) hW)
        (mul_le_mul hr0 (pow_le_pow_left₀ (abs_nonneg _) hZ 2) (by positivity) (by positivity))
      _ = _ := by ring
  have huu : |partialU D (partialU D r) p| ≤ W*K+a*K^3 := by
    have heU := he.1
    unfold GT03.constraintU at heU
    have heq : partialU D (partialU D r) p =
        partialU D ω p * partialU D r p - r p * (partialU D φ p)^2 := by
      change _ - partialU D ω p * partialU D r p + _ = 0 at heU
      linarith
    rw [heq]
    exact hbound _ _ _ hw.2 hr.1 hφu
  have hvv : |partialV D (partialV D r) p| ≤ W*K+a*K^3 := by
    have heV := he.2
    unfold GT03.constraintV at heV
    have heq : partialV D (partialV D r) p =
        partialV D ω p * partialV D r p - r p * (partialV D φ p)^2 := by
      change _ - partialV D ω p * partialV D r p + _ = 0 at heV
      linarith
    rw [heq]
    exact hbound _ _ _ hw.1 hr.2 hφv
  have huv : |partialU D (partialV D r) p| ≤ |Λ| *a*K^2/2 := by
    have heq : partialU D (partialV D r) p = Λ*Ω2 p*r p/2 := by
      have hh := (hs.2.2.2.2.2.2 p hp.2.2.2).2.1
      linarith
    rw [heq,abs_div,abs_mul,abs_mul,abs_of_pos (hs.2.2.2.2.2.1 p hp.2.2.2)]
    norm_num
    calc |Λ| *Ω2 p*|r p|/2 ≤ |Λ| *K*(a*K)/2 := by
          gcongr
          · exact hb.lapseUpper p hp
      _ = _ := by ring
  have hvu : |partialV D (partialU D r) p| ≤ |Λ| *a*K^2/2 := by
    rw [Calc.partialV_partialU_comm hs.2.1
      (fun q hq => DoubleNull.mem_closure_interior_of_isDevelopment hdev hq)
      (hs.2.2.2.1.of_le (by norm_num)) hp.2.2.2]
    exact huv
  change |partialV D ω p| + |partialU D ω p| + _ ≤ _
  dsimp only [geometryBound]
  change _ ≤ 2*W+2*(W*K+a*K^3)+|Λ| *a*K^2
  linarith [hw.1,hw.2]

/-- The classical C2 supremum norm on the source centre interval, allowing
the half-open interval of P-open. This extends the landed closed-interval
`YClass.ckNorm` convention (674): it is the
supremum of all absolute within-interval derivatives of orders zero to two. -/
noncomputable def gaugeC2Norm (I : Set ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup {b | ∃ j ≤ 2, ∃ t ∈ I, b = |iteratedDerivWithin j g I t|}

/-- The gauge constant in CT P-1,.
The source shorthand C(K) uses the node's CONSTANT_SCOPE (K,M,a,|Lambda|).
The explicit choice below is independent of M and of all top-order norms. -/
noncomputable def gaugeBound (K a L : ℝ) : ℝ :=
  2*a*K+2*K+2*geometryBound K a L

/-- Graph node CTX-PERS#P1: the actual landed
centre gauge is C2 on the same centre interval, has g''=2a', and has a uniform
C2 norm. This works for both a half-open and a closed source interval.
The interval hypotheses only specify the domain of the claimed gauge. -/
theorem ctxPersP1_gauge_jets {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω2 r φ)
    {I : Set ℝ} (hI : I.OrdConnected) (hnt : I.Nontrivial) (h0 : (0 : ℝ) ∈ I)
    (hΓ : ∀ t ∈ I, (t,t) ∈ lowerRegion a D) :
    let g := Gt05b.centreGauge D r 0
    ContDiffOn ℝ 2 g I ∧
    (∀ t ∈ I, derivWithin (derivWithin g I) I t =
      2 * derivWithin (fun s => partialV D r (s,s)) I t) ∧
    (∀ j ≤ 2, ∀ t ∈ I, |iteratedDerivWithin j g I t| ≤ gaugeBound K a |Λ|) := by
  dsimp only
  let g := Gt05b.centreGauge D r 0
  let G := geometryBound K a |Λ|
  have hs := hdev.2.2.2.2.2.1
  have hp0 := hΓ 0 h0
  have hK : 0 < K := (hs.2.2.2.2.2.1 (0,0) hp0.2.2.2).trans_le (hb.lapseUpper (0,0) hp0)
  have ha : 0 ≤ a := hp0.2.2.1
  have hG : 0 ≤ G := by dsimp [G,geometryBound,lapseBound]; positivity
  have hU := Calc.uniqueDiffOn_of_ordConnected hI hnt
  have hg := Gt05b.gt34_backGauge_interval hI hnt h0 hs.2.1 hs.2.2.2.1
    (fun t ht => (hΓ t ht).2.2.2)
    (fun t ht => (BPIds2.gt04_centre_firstOrder
      (BPIds2.gt04_regularCentre_of_isDevelopment hdev) (hΓ t ht).2.2.2).2.1)
  have hgd : ∀ t ∈ I, derivWithin g I t = 2*partialV D r (t,t) := hg.2.2.2.1
  have hgHas : ∀ t ∈ I, HasDerivWithinAt g (2*partialV D r (t,t)) I t := hg.2.2.1
  have hga0 : g 0 = 0 := hg.2.2.2.2
  have hga : ∀ t ∈ I, |g t| ≤ 2*a*K := by
    intro t ht
    have hm := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hgHas
      (fun s hss => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
        exact mul_le_mul_of_nonneg_left
          (ctxPersP1_radiusFirst_bounds hdev hb (hΓ s hss)).2 (by norm_num)) h0 ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs,hga0,sub_zero,sub_zero,
      abs_of_nonneg (hΓ t ht).1] at hm
    have hh := mul_le_mul_of_nonneg_left (hΓ t ht).2.2.1 (show 0 ≤ 2*K by positivity)
    nlinarith
  have hgdBound : ∀ t ∈ I, |derivWithin g I t| ≤ 2*K := by
    intro t ht
    rw [hgd t ht,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul_of_nonneg_left (ctxPersP1_radiusFirst_bounds hdev hb (hΓ t ht)).2
      (show (0:ℝ) ≤ 2 by norm_num)
  have haHas : ∀ t ∈ I, HasDerivWithinAt (fun s => partialV D r (s,s))
      (partialV D (partialV D r) (t,t)) I t := by
    intro t ht
    exact (BPIds2.gt04_centre_aDerivative (BPIds2.gt04_regularCentre_of_isDevelopment hdev)
      (hΓ t ht).2.2.2).mono (fun s hss => (hΓ s hss).2.2.2)
  have hgg : ∀ t ∈ I, derivWithin (derivWithin g I) I t =
      2*partialV D (partialV D r) (t,t) := by
    intro t ht
    have hh := (haHas t ht).const_mul 2
    exact (hh.congr (fun s hss => hgd s hss) (hgd t ht)).derivWithin (hU t ht)
  have hggBound : ∀ t ∈ I, |derivWithin (derivWithin g I) I t| ≤ 2*G := by
    intro t ht
    have hh := ctxPersP1_geometry hdev hb (hΓ t ht)
    have hrad : |partialV D (partialV D r) (t,t)| ≤ G := by
      dsimp only [G]
      linarith [abs_nonneg (partialV D (fun p => Real.log (Ω2 p)) (t,t)),
        abs_nonneg (partialU D (fun p => Real.log (Ω2 p)) (t,t)),
        abs_nonneg (partialU D (partialU D r) (t,t)),
        abs_nonneg (partialU D (partialV D r) (t,t)),
        abs_nonneg (partialV D (partialU D r) (t,t))]
    rw [hgg t ht,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul_of_nonneg_left hrad (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨hg.2.1.contDiffOn.of_le (by norm_num), ?_, ?_⟩
  · intro t ht
    rw [hgg t ht, (haHas t ht).derivWithin (hU t ht)]
  · intro j hj t ht
    interval_cases j
    · simp only [iteratedDerivWithin_zero]
      have hh := hga t ht
      dsimp [gaugeBound]
      linarith
    · simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
      have hh := hgdBound t ht
      dsimp [gaugeBound]
      nlinarith
    · simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
      have hh := hggBound t ht
      dsimp [gaugeBound]
      nlinarith

/-- Graph node CTX-PERS#P1: the
pointwise classical gauge jet estimates give its C2 supremum bound. -/
theorem ctxPersP1_gauge {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω2 r φ)
    {I : Set ℝ} (hI : I.OrdConnected) (hnt : I.Nontrivial) (h0 : (0 : ℝ) ∈ I)
    (hΓ : ∀ t ∈ I, (t,t) ∈ lowerRegion a D) :
    let g := Gt05b.centreGauge D r 0
    ContDiffOn ℝ 2 g I ∧
    (∀ t ∈ I, derivWithin (derivWithin g I) I t =
      2 * derivWithin (fun s => partialV D r (s,s)) I t) ∧
    gaugeC2Norm I g ≤ gaugeBound K a |Λ| := by
  dsimp only
  have hh := ctxPersP1_gauge_jets hdev hb hI hnt h0 hΓ
  refine ⟨hh.1,hh.2.1,?_⟩
  change sSup {b | ∃ j ≤ 2, ∃ t ∈ I,
    b = |iteratedDerivWithin j (Gt05b.centreGauge D r 0) I t|} ≤ _
  apply csSup_le
  · exact ⟨|iteratedDerivWithin 0 (Gt05b.centreGauge D r 0) I 0|,
      0,by norm_num,0,h0,rfl⟩
  · rintro b ⟨j,hj,t,ht,rfl⟩
    exact hh.2.2 j hj t ht

/-- Graph node CTX-PERS#P1: all gauge
jets through order two are bounded on the source interval, so the real
supremum norm is taken over a bounded set also in the half-open case. -/
theorem ctxPersP1_gauge_bounded {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω2 r φ)
    {I : Set ℝ} (hI : I.OrdConnected) (hnt : I.Nontrivial) (h0 : (0 : ℝ) ∈ I)
    (hΓ : ∀ t ∈ I, (t,t) ∈ lowerRegion a D) :
    BddAbove {b | ∃ j ≤ 2, ∃ t ∈ I,
      b = |iteratedDerivWithin j (Gt05b.centreGauge D r 0) I t|} := by
  refine ⟨gaugeBound K a |Λ|,?_⟩
  rintro b ⟨j,hj,t,ht,rfl⟩
  exact (ctxPersP1_gauge_jets hdev hb hI hnt h0 hΓ).2.2 j hj t ht

/-- Graph node CTX-PERS#P1, domain bookkeeping: restriction preserves exactly the source (K) bounds. -/
theorem LowerBounds.mono {K : ℝ} {S T D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hb : LowerBounds K S D Ω2 r φ) (hTS : T ⊆ S) : LowerBounds K T D Ω2 r φ :=
  ⟨fun p hp => hb.scalar p (hTS hp), fun p hp => hb.lapseLower p (hTS hp),
    fun p hp => hb.lapseUpper p (hTS hp), fun p hp => hb.radiusVLower p (hTS hp),
    fun p hp => hb.radiusVUpper p (hTS hp), fun p hp => hb.radiusULower p (hTS hp),
    fun p hp => hb.radiusUUpper p (hTS hp)⟩

/-- Graph node CTX-PERS#P1, P-open:
the requested full geometry sum and the gauge C2 bound on Delta_p and [0,a).
The explicit constants are chosen as functions of K,a,|Lambda| before any solution;
the source data bound M may be arbitrary. No top-order boundedness is assumed. -/
theorem ctxPersP1_open {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} (ha : 0 < a)
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ) (ho : (a,a) ∉ D)
    (hfill : CentreExt.centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (CentreExt.centreTriangle 0 a \ {(a,a)}) D Ω2 r φ) :
    (∀ p ∈ CentreExt.centreTriangle 0 a \ {(a,a)},
      |partialV D (fun p => Real.log (Ω2 p)) p| +
      |partialU D (fun p => Real.log (Ω2 p)) p| +
      (|partialU D (partialU D r) p| + |partialU D (partialV D r) p| +
        |partialV D (partialU D r) p| + |partialV D (partialV D r) p|) ≤
          geometryBound K a |Λ|) ∧
    (let g := Gt05b.centreGauge D r 0;
      ContDiffOn ℝ 2 g (Ico 0 a) ∧
      (∀ t ∈ Ico 0 a, derivWithin (derivWithin g (Ico 0 a)) (Ico 0 a) t =
        2 * derivWithin (fun s => partialV D r (s,s)) (Ico 0 a) t) ∧
      gaugeC2Norm (Ico 0 a) g ≤ gaugeBound K a |Λ|) := by
  have hsub : lowerRegion a D ⊆ CentreExt.centreTriangle 0 a \ {(a,a)} := by
    intro p hp
    refine ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩, ?_⟩
    intro he
    have heq : p = (a,a) := he
    rw [heq] at hp
    exact ho hp.2.2.2
  have hb' := hb.mono hsub
  refine ⟨fun p hp => ctxPersP1_geometry hdev hb' ⟨hp.1.1,hp.1.2.1,hp.1.2.2,hfill hp⟩, ?_⟩
  have hnt : (Ico (0:ℝ) a).Nontrivial := by
    refine ⟨0,⟨le_rfl,ha⟩,a/2,⟨by linarith,by linarith⟩,?_⟩
    linarith
  apply ctxPersP1_gauge hdev hb' ordConnected_Ico hnt ⟨le_rfl,ha⟩
  intro t ht
  refine ⟨ht.1,le_rfl,ht.2.le,hfill ⟨⟨ht.1,le_rfl,ht.2.le⟩,?_⟩⟩
  intro he
  have heq : (t,t) = (a,a) := he
  have hh := congrArg Prod.fst heq
  exact ht.2.ne hh

/-- Graph node CTX-PERS#P1, P-closed:
the identical uniform geometry and gauge estimates hold on the closed triangle,
with classical within-closed-interval derivatives also at the top centre point. -/
theorem ctxPersP1_closed {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} (ha : 0 < a)
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hfill : CentreExt.centreTriangle 0 a ⊆ D)
    (hb : LowerBounds K (CentreExt.centreTriangle 0 a) D Ω2 r φ) :
    (∀ p ∈ CentreExt.centreTriangle 0 a,
      |partialV D (fun p => Real.log (Ω2 p)) p| +
      |partialU D (fun p => Real.log (Ω2 p)) p| +
      (|partialU D (partialU D r) p| + |partialU D (partialV D r) p| +
        |partialV D (partialU D r) p| + |partialV D (partialV D r) p|) ≤
          geometryBound K a |Λ|) ∧
    (let g := Gt05b.centreGauge D r 0;
      ContDiffOn ℝ 2 g (Icc 0 a) ∧
      (∀ t ∈ Icc 0 a, derivWithin (derivWithin g (Icc 0 a)) (Icc 0 a) t =
        2 * derivWithin (fun s => partialV D r (s,s)) (Icc 0 a) t) ∧
      gaugeC2Norm (Icc 0 a) g ≤ gaugeBound K a |Λ|) := by
  have hb' := hb.mono (show lowerRegion a D ⊆ CentreExt.centreTriangle 0 a from
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1⟩)
  refine ⟨fun p hp => ctxPersP1_geometry hdev hb' ⟨hp.1,hp.2.1,hp.2.2,hfill hp⟩, ?_⟩
  have hnt : (Icc (0:ℝ) a).Nontrivial :=
    ⟨0,⟨le_rfl,ha.le⟩,a,⟨ha.le,le_rfl⟩,ha.ne⟩
  exact ctxPersP1_gauge hdev hb' ordConnected_Icc hnt ⟨le_rfl,ha.le⟩
    (fun t ht => ⟨ht.1,le_rfl,ht.2,hfill ⟨ht.1,le_rfl,ht.2⟩⟩)

/-- Graph node CTX-PERS#P1, norm convention (674):
on a closed interval the gauge norm is exactly the landed classical ckNorm. -/
theorem ctxPersP1_gaugeNorm_closed (a : ℝ) (g : ℝ → ℝ) :
    gaugeC2Norm (Icc 0 a) g = YClass.ckNorm 2 a g := rfl

/-- Graph node CTX-PERS#P1, quantified constant scope
(DEPGRAPH CONSTANT_SCOPE): for fixed
K,M,a,|Lambda| choose the two nonnegative constants BEFORE the development,
data, alpha, cone radius, source point, and gauge interval. The data norm
hypotheses are retained verbatim here; the stronger estimates above do not
need them. The open/closed source carriers are supplied by ctxPersP1_open
and ctxPersP1_closed, respectively. -/
theorem ctxPersP1_uniform (K M a L : ℝ) :
    ∃ C ≥ 0, ∃ Cg ≥ 0,
    ∀ (Λ R α : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      |Λ| = L → IsDevelopment 2 Λ R d D Ω2 r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      LowerBounds K (lowerRegion a D) D Ω2 r φ →
      (∀ p ∈ lowerRegion a D,
        |partialV D (fun p => Real.log (Ω2 p)) p| +
        |partialU D (fun p => Real.log (Ω2 p)) p| +
        (|partialU D (partialU D r) p| + |partialU D (partialV D r) p| +
          |partialV D (partialU D r) p| + |partialV D (partialV D r) p|) ≤ C) ∧
      (∀ (I : Set ℝ), I.OrdConnected → I.Nontrivial → (0 : ℝ) ∈ I →
        (∀ t ∈ I, (t,t) ∈ lowerRegion a D) →
        (let g := Gt05b.centreGauge D r 0;
          ContDiffOn ℝ 2 g I ∧
          (∀ t ∈ I, derivWithin (derivWithin g I) I t =
            2 * derivWithin (fun s => partialV D r (s,s)) I t) ∧
          gaugeC2Norm I g ≤ Cg)) := by
  refine ⟨|geometryBound K a L|,abs_nonneg _,|gaugeBound K a L|,abs_nonneg _,?_⟩
  intro Λ R α d D Ω2 r φ hΛ hdev _hd _hdNorm hb
  constructor
  · intro p hp
    have hh := ctxPersP1_geometry hdev hb hp
    rw [hΛ] at hh
    exact hh.trans (le_abs_self _)
  · intro I hI hnt h0 hΓ
    have hh := ctxPersP1_gauge hdev hb hI hnt h0 hΓ
    refine ⟨hh.1,hh.2.1,?_⟩
    have hn := hh.2.2
    rw [hΛ] at hn
    exact hn.trans (le_abs_self _)

end CriticalCollapse.BdBondi
