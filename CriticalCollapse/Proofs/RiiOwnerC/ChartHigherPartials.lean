module

public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.RiiOwnerC.ProductJets

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set Filter Topology DoubleNull

/-- Source chart calculus for #lapse-second-derivatives and #dV3-phi,
arXiv v1 L.1814--1759 and L.1785: natural powers of the negative chart
coordinate have their one-sided within-domain derivatives on every edge. -/
theorem partialV_abs_snd_pow {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hp : p.2 < 0) (k : ℕ) :
    partialV D (fun q => |q.2|^k) p = -(k:ℝ)*|p.2|^(k-1) := by
  have hd : HasDerivAt (fun t : ℝ => (-t)^k)
      ((k:ℝ)*(-p.2)^(k-1)*(-1)) p.2 := (hasDerivAt_neg p.2).pow k
  have hd' := hd.comp_hasFDerivAt p (hasFDerivAt_snd : HasFDerivAt
    (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p)
  have he : (fun q : ℝ × ℝ => |q.2|^k) =ᶠ[𝓝 p] (fun q => (-q.2)^k) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
    rw [abs_of_neg hq]
  have H := hd'.congr_of_eventuallyEq he
  rw [partialV_eq_of_hasFDerivWithinAt H.hasFDerivWithinAt hD]
  simp [smul_eq_mul,abs_of_neg hp]

/-- Source chart calculus for #lapse-second-derivatives and #dV3-phi,
arXiv v1 L.1814--1759 and L.1785: the first two V derivatives of any pulled
back source field, with the full chain-rule coefficient. -/
theorem chart_partialV_second {n : ℕ} (hn : 1 ≤ n)
    {D P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hP : UniqueDiffOn ℝ P)
    (hneg : ∀ p ∈ P, p.2 < 0) (hmap : MapsTo (Eiib299.chartW n) P D)
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ P) :
    partialV P (partialV P (fun q => f (Eiib299.chartW n q))) p =
      -(2*(n:ℝ))*(2*(n:ℝ)-1)*|p.2|^(2*n-2)*partialV D f (Eiib299.chartW n p) +
      (2*(n:ℝ)*|p.2|^(2*n-1))^2*partialV D (partialV D f) (Eiib299.chartW n p) := by
  let J : ℝ × ℝ → ℝ := fun q => 2*(n:ℝ)*|q.2|^(2*n-1)
  have hJ (q : ℝ × ℝ) (hq : q ∈ P) : DifferentiableWithinAt ℝ J P q := by
    have hd := ((hasDerivAt_neg q.2).pow (2*n-1)).comp_hasFDerivAt q
      (hasFDerivAt_snd : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    have he : (fun z : ℝ × ℝ => |z.2|^(2*n-1)) =ᶠ[𝓝 q]
        (fun z => (-z.2)^(2*n-1)) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds (hneg q hq)] with z hz
      rw [abs_of_neg hz]
    exact ((hd.congr_of_eventuallyEq he).differentiableAt.const_mul _).differentiableWithinAt
  have hv := contDiffOn_partialV (n:=1) hf hD
  have hvc := fun q hq => (hv.differentiableOn (by norm_num) _ (hmap hq)).comp q
    (Eiib299.chartW_hasFDerivAt (hneg q hq)).differentiableAt.differentiableWithinAt hmap
  have he : EqOn (partialV P (fun q => f (Eiib299.chartW n q)))
      (fun q => J q*partialV D f (Eiib299.chartW n q)) P := by
    intro q hq
    exact (RiiOwnerB.chart_partials hP hneg hmap (hf.differentiableOn (by norm_num)) hq).2
  have hvcp : DifferentiableWithinAt ℝ (fun q => partialV D f (Eiib299.chartW n q)) P p := by
    simpa only [Function.comp_def] using hvc p hp
  rw [partialV_congr he hp,partialV_mul (hP p hp) (hJ p hp) hvcp]
  have hJv : partialV P J p = -(2*(n:ℝ))*(2*(n:ℝ)-1)*|p.2|^(2*n-2) := by
    rw [GT03.partialV_const_mul (2*(n:ℝ)) (hP p hp)]
    · rw [partialV_abs_snd_pow (hP p hp) (hneg p hp)]
      have he : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [he,show 2*n-1-1=2*n-2 by omega]
      ring
    · have heq : (fun q => (1/(2*(n:ℝ)))*J q) =
          (fun q : ℝ × ℝ => |q.2|^(2*n-1)) := by
        funext q
        dsimp only [J]
        have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
        field_simp
      rw [← heq]
      exact (hJ p hp).const_mul _
  rw [hJv,(RiiOwnerB.chart_partials hP hneg hmap (hv.differentiableOn (by norm_num)) hp).2]
  dsimp only [J]
  ring

/-- Auxiliary differentiability for the source chart at arXiv v1 L.1844:
absolute-coordinate natural powers are smooth away from V=0, also on
one-sided carriers. -/
theorem abs_snd_pow_differentiableOn {P : Set (ℝ × ℝ)}
    (hneg : ∀ p ∈ P, p.2 < 0) (k : ℕ) :
    DifferentiableOn ℝ (fun p : ℝ × ℝ => |p.2|^k) P := by
  intro p hp
  have hd := ((hasDerivAt_neg p.2).pow k).comp_hasFDerivAt p
    (hasFDerivAt_snd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p)
  have he : (fun q : ℝ × ℝ => |q.2|^k) =ᶠ[𝓝 p] (fun q => (-q.2)^k) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds (hneg p hp)] with q hq
    rw [abs_of_neg hq]
  exact (hd.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt

/-- Source chart calculus for #dV3-phi and #dV3-lapse-cancellation,
arXiv v1 L.1844 and L.1807: all three chain-rule terms, with exact signs and
coefficients, transfer third outgoing derivatives from the source chart.
Every derivative is within its explicitly stated carrier. -/
theorem chart_partialV_third {n : ℕ} (hn : 2 ≤ n)
    {D P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hP : UniqueDiffOn ℝ P)
    (hneg : ∀ p ∈ P, p.2 < 0) (hmap : MapsTo (Eiib299.chartW n) P D)
    (hf : ContDiffOn ℝ 3 f D) {p : ℝ × ℝ} (hp : p ∈ P) :
    partialV P (partialV P (partialV P (fun q => f (Eiib299.chartW n q)))) p =
      (2*(n:ℝ))*(2*(n:ℝ)-1)*(2*(n:ℝ)-2)*|p.2|^(2*n-3)*
        partialV D f (Eiib299.chartW n p) -
      3*(2*(n:ℝ))^2*(2*(n:ℝ)-1)*|p.2|^(4*n-3)*
        partialV D (partialV D f) (Eiib299.chartW n p) +
      (2*(n:ℝ))^3*|p.2|^(6*n-3)*
        partialV D (partialV D (partialV D f)) (Eiib299.chartW n p) := by
  let J : ℝ × ℝ → ℝ := fun q => 2*(n:ℝ)*|q.2|^(2*n-1)
  let H : ℝ × ℝ → ℝ := fun q => -(2*(n:ℝ))*(2*(n:ℝ)-1)*|q.2|^(2*n-2)
  have hJ : DifferentiableOn ℝ J P := (abs_snd_pow_differentiableOn hneg (2*n-1)).const_mul _
  have hH : DifferentiableOn ℝ H P := (abs_snd_pow_differentiableOn hneg (2*n-2)).const_mul _
  have hv := contDiffOn_partialV (n:=2) hf hD
  have hvv := contDiffOn_partialV (n:=1) hv hD
  have hvc : DifferentiableOn ℝ (fun q => partialV D f (Eiib299.chartW n q)) P := by
    intro q hq
    simpa only [Function.comp_def] using
      (hv.differentiableOn (by norm_num) _ (hmap hq)).comp q
        (Eiib299.chartW_hasFDerivAt (hneg q hq)).differentiableAt.differentiableWithinAt hmap
  have hvvc : DifferentiableOn ℝ (fun q => partialV D (partialV D f) (Eiib299.chartW n q)) P := by
    intro q hq
    simpa only [Function.comp_def] using
      (hvv.differentiableOn (by norm_num) _ (hmap hq)).comp q
        (Eiib299.chartW_hasFDerivAt (hneg q hq)).differentiableAt.differentiableWithinAt hmap
  have he : EqOn (partialV P (partialV P (fun q => f (Eiib299.chartW n q))))
      (fun q => H q*partialV D f (Eiib299.chartW n q)+
        J q^2*partialV D (partialV D f) (Eiib299.chartW n q)) P := by
    intro q hq
    exact chart_partialV_second (by omega) hD hP hneg hmap (hf.of_le (by norm_num)) hq
  rw [partialV_congr he hp,
    partialV_add (f:=fun q => H q*partialV D f (Eiib299.chartW n q))
      (g:=fun q => J q^2*partialV D (partialV D f) (Eiib299.chartW n q))
      (hP p hp) ((hH p hp).mul (hvc p hp)) (((hJ p hp).pow 2).mul (hvvc p hp)),
    partialV_mul (f:=H) (g:=fun q => partialV D f (Eiib299.chartW n q))
      (hP p hp) (hH p hp) (hvc p hp),
    partialV_mul (f:=fun q => J q^2) (g:=fun q => partialV D (partialV D f) (Eiib299.chartW n q))
      (hP p hp) ((hJ p hp).pow 2) (hvvc p hp)]
  have hJv : partialV P J p = H p := by
    rw [GT03.partialV_const_mul _ (hP p hp) (abs_snd_pow_differentiableOn hneg (2*n-1) p hp),
      partialV_abs_snd_pow (hP p hp) (hneg p hp)]
    have hncast : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hncast,show 2*n-1-1=2*n-2 by omega]
    dsimp [H]
    ring
  have hHv : partialV P H p = (2*(n:ℝ))*(2*(n:ℝ)-1)*(2*(n:ℝ)-2)*|p.2|^(2*n-3) := by
    rw [GT03.partialV_const_mul _ (hP p hp) (abs_snd_pow_differentiableOn hneg (2*n-2) p hp),
      partialV_abs_snd_pow (hP p hp) (hneg p hp)]
    have hncast : ((2*n-2:ℕ):ℝ) = 2*(n:ℝ)-2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hncast,show 2*n-2-1=2*n-3 by omega]
    ring
  have hJ2v : partialV P (fun q => J q^2) p = 2*J p*H p := by
    have heq : (fun q => J q^2) = (fun q => J q*J q) := by funext q; ring
    rw [heq,partialV_mul (hP p hp) (hJ p hp) (hJ p hp),hJv]
    ring
  rw [hJ2v,hHv,
    (RiiOwnerB.chart_partials hP hneg hmap (hv.differentiableOn (by norm_num)) hp).2,
    (RiiOwnerB.chart_partials hP hneg hmap (hvv.differentiableOn (by norm_num)) hp).2]
  have hpow2 : |p.2|^(2*n-1)*|p.2|^(2*n-2) = |p.2|^(4*n-3) := by
    rw [← pow_add,show (2*n-1)+(2*n-2)=4*n-3 by omega]
  have hpow3 : (|p.2|^(2*n-1))^2*|p.2|^(2*n-1) = |p.2|^(6*n-3) := by
    rw [← pow_mul,← pow_add,show (2*n-1)*2+(2*n-1)=6*n-3 by omega]
  dsimp only [J,H]
  linear_combination
    (-3*(2*(n:ℝ))^2*(2*(n:ℝ)-1)*partialV D (partialV D f) (Eiib299.chartW n p))*hpow2 +
    ((2*(n:ℝ))^3*partialV D (partialV D (partialV D f)) (Eiib299.chartW n p))*hpow3

end CriticalCollapse.RiiOwnerC
