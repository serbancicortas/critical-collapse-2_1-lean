module

public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.Rrx294.LogPower
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.B0x287.Radius
public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart

@[expose] public section

namespace CriticalCollapse.Cond

open B0 B0x287 Elem NCData O2Chain Rrx294 Set

set_option autoImplicit false

private theorem bounded_firstStrip_log {ε x B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hx : |uEps ε| ≤ x) (hx₁ : x ≤ 1) (hB : 0 ≤ B) :
    B * ε * (1 + Real.log (1 / x)) ≤ B * (1 + Real.log 2) := by
  have hx₀ := (abs_pos.mpr (uEps_neg hε).ne).trans_le hx
  rw [one_div,Real.log_inv,← abs_of_nonpos (Real.log_nonpos hx₀.le hx₁)]
  have hlog := rrP_logWidth hε hx hx₁
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [mul_add, mul_one]
  exact add_le_add hε₁ hlog

private theorem firstStrip_chart_ratio {ε B x s d₀ d₁ e₀ e₁ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 ≤ B)
    (hx : |uEps ε| ≤ x) (hx₁ : x ≤ 1) (hs : |uEps ε| ≤ s) (hs₁ : s ≤ 1)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (he₀ : 0 < e₀) (he₁ : 0 < e₁)
    (hlog₀ : |Real.log e₀ - Real.log d₀| ≤ B * ε * (1 + Real.log (1 / x)))
    (hlog₁ : |Real.log e₁ - Real.log d₁| ≤ B * ε * (1 + Real.log (1 / s))) :
    e₁ / e₀ ≤ Real.exp (2 * B * (1 + Real.log 2)) * (d₁ / d₀) := by
  let M := B * (1 + Real.log 2)
  have h₀ : |Real.log e₀ - Real.log d₀| ≤ M :=
    hlog₀.trans (bounded_firstStrip_log hε hε₁ hx hx₁ hB)
  have h₁ : |Real.log e₁ - Real.log d₁| ≤ M :=
    hlog₁.trans (bounded_firstStrip_log hε hε₁ hs hs₁ hB)
  have hdiff : Real.log e₁ - Real.log d₁ - (Real.log e₀ - Real.log d₀) ≤ 2*M := by
    linarith only [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  have hexp := Real.exp_le_exp.mpr hdiff
  rw [Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_log he₀,Real.exp_log he₁,
    Real.exp_log hd₀,Real.exp_log hd₁] at hexp
  calc
    e₁ / e₀ = (e₁ / d₁ / (e₀ / d₀)) * (d₁ / d₀) := by
      field_simp
    _ ≤ Real.exp (2 * M) * (d₁ / d₀) :=
      mul_le_mul_of_nonneg_right hexp (div_nonneg hd₁.le hd₀.le)
    _ = _ := by dsimp [M]; ring_nf

/-- A uniform log comparison at two points with the same outgoing label
converts the background radius upper and lower rows to the physical
perturbed outgoing-derivative ratio. -/
theorem firstStrip_bondi_outgoing_ratio {D De : Set (ℝ × ℝ)}
    {r re : ℝ × ℝ → ℝ} {u t v : ℝ}
    {m me a ae ε B L T X : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 < B)
    (hx : |uEps ε| ≤ |u|) (hx₁ : |u| ≤ 1)
    (hs : |uEps ε| ≤ |t|) (hs₁ : |t| ≤ 1)
    (hX : 0 < X)
    (hd : ∀ w ∈ ({u,t} : Set ℝ), 0 < chartVPartial m a D r (w,v))
    (he : ∀ w ∈ ({u,t} : Set ℝ), 0 < chartVPartial me ae De re (w,v))
    (hlog : ∀ w ∈ ({u,t} : Set ℝ),
      |Real.log (chartVPartial me ae De re (w,v)) - Real.log (chartVPartial m a D r (w,v))| ≤
        B * ε * (1 + Real.log (1 / |w|)))
    (hLower : X / B ≤ chartVPartial m a D r (u,v))
    (hUpper : chartVPartial m a D r (t,v) ≤ L * T) :
    partialV De re (t,v) / partialV De re (u,v) ≤
      (Real.exp (2 * B * (1 + Real.log 2)) * L * B) * (T / X) := by
  have hu : u ∈ ({u,t} : Set ℝ) := by simp
  have ht : t ∈ ({u,t} : Set ℝ) := by simp
  let d₀ := chartVPartial m a D r (u,v)
  let d₁ := chartVPartial m a D r (t,v)
  let e₀ := chartVPartial me ae De re (u,v)
  let e₁ := chartVPartial me ae De re (t,v)
  have hcomparison : e₁ / e₀ ≤ Real.exp (2 * B * (1 + Real.log 2)) * (d₁ / d₀) :=
    firstStrip_chart_ratio hε hε₁ hB.le hx hx₁ hs hs₁
      (hd u hu) (hd t ht) (he u hu) (he t ht) (hlog u hu) (hlog t ht)
  have hfactor : 2 * me * |v|^ae ≠ 0 := by
    intro hz
    have hpos := he u hu
    change 0 < (2 * me * |v|^ae) * partialV De re (u,v) at hpos
    rw [hz, zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  have hcancel : e₁ / e₀ = partialV De re (t,v) / partialV De re (u,v) := by
    dsimp [e₁,e₀,chartVPartial]
    exact mul_div_mul_left _ _ hfactor
  have hT : 0 ≤ L * T := (hd t ht).le.trans hUpper
  have hdiv : d₁ / d₀ ≤ (L*T)/(X/B) :=
    (div_le_div_of_nonneg_right hUpper (hd u hu).le).trans
      (div_le_div_of_nonneg_left hT (div_pos hX hB) hLower)
  rw [← hcancel]
  exact hcomparison.trans ((mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le).trans_eq (by
    rw [div_div_eq_mul_div]
    ring))

/-- Retain both outgoing scales in the characteristic kernel by combining
the fixed-ray derivative comparison with the two radius size bounds. -/
theorem firstStrip_bondi_kernel_of_ratio {D : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} {u t v B K Q : ℝ}
    (hu : 0 < |u|) (hB : 0 < B)
    (hru : |u|/B ≤ r (u,v)) (hrt : r (t,v) ≤ B*|t|)
    (hratio₀ : 0 ≤ partialV D r (t,v) / partialV D r (u,v))
    (hratio : partialV D r (t,v) / partialV D r (u,v) ≤ K * Q) :
    Real.sqrt (r (t,v) / r (u,v)) *
      (partialV D r (t,v) / partialV D r (u,v))^2 ≤
      B*K^2 * (Real.sqrt (|t| / |u|) * Q^2) := by
  have hpos := (div_pos hu hB).trans_le hru
  have hR : r (t,v) / r (u,v) ≤ B^2*(|t|/|u|) := by
    calc
      _ ≤ (B*|t|)/r (u,v) := div_le_div_of_nonneg_right hrt hpos.le
      _ ≤ (B*|t|)/(|u|/B) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hu hB) hru
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hS := Real.sqrt_le_sqrt hR
  rw [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB.le] at hS
  calc
    _ ≤ (B * Real.sqrt (|t|/|u|)) * (K*Q)^2 :=
      mul_le_mul hS (pow_le_pow_left₀ hratio₀ hratio 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- The original physical perturbed kernel on the first strip, with
the retained two-scale comparison for all points on one ray. -/
theorem firstStrip_bondi_retained_kernel {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn ε B C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (huIn : -1 ≤ uIn) (hB : 0 < B)
    {D DB : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ} :
    let c := b0c n
    let S := RrChainC.firstStrip c Λ uIn ε
    let dv := chartVPartial n (c^2) DB
    let dve := chartVPartial (RrChainC.firstStripIndex c ε) ((cEps c ε)^2) D
    let A := fun p : ℝ × ℝ =>
      |p.1|^(c^2+2) + |b0Vchart n p.2|^(2*(n:ℝ)-1)
    (∀ p ∈ S,
      |p.1|/B ≤ re p ∧ re p ≤ B*|p.1| ∧
      0 < dv r p ∧ 0 < dve re p ∧ A p/B ≤ dv r p ∧ dv r p ≤ C*A p ∧
      |Real.log (dve re p) - Real.log (dv r p)| ≤
        B*ε*(1 + Real.log (1 / |p.1|))) →
    ∀ u t v : ℝ, (u,v) ∈ S → (t,v) ∈ S →
      Real.sqrt (re (t,v) / re (u,v)) *
        (partialV D re (t,v) / partialV D re (u,v))^2 ≤
        B*(Real.exp (2 * B * (1 + Real.log 2))*C*B)^2 *
          (Real.sqrt (|t|/|u|) * (A (t,v)/A (u,v))^2) := by
  intro c S dv dve A h u t v hu ht
  have hscale (p : ℝ × ℝ) (hp : p ∈ S) : |uEps ε| ≤ |p.1| ∧ |p.1| ≤ 1 := by
    rw [abs_of_neg (uEps_neg hε), abs_of_neg (hp.1.2.1.trans_lt (uEps_neg hε))]
    exact ⟨neg_le_neg hp.1.2.1, by linarith only [huIn,hp.1.1]⟩
  have hxu : 0 < |u| := (abs_pos.mpr (uEps_neg hε).ne).trans_le (hscale _ hu).1
  have hAu : 0 < A (u,v) :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hxu _) (by positivity)
  have hcε : (cEps c ε)^2 < 1 := by
    have hc : c^2 < 1 := (b0Par_c_sq_mem n hn).1.2
    rw [cEps,mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans_lt hc
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hε₁)
      (sub_le_self 1 hε.le) 2
  have hm : 0 ≤ RrChainC.firstStripIndex c ε := by
    unfold RrChainC.firstStripIndex
    exact one_div_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hcε.le))
  have hk : 0 ≤ 2*RrChainC.firstStripIndex c ε*|v|^((cEps c ε)^2) := by positivity
  have hV (w : ℝ) (hw : (w,v) ∈ S) : 0 < partialV D re (w,v) := by
    have hh := (h _ hw).2.2.2.1
    change 0 < (2*RrChainC.firstStripIndex c ε*|v|^((cEps c ε)^2))*partialV D re (w,v) at hh
    by_contra! hneg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hk hneg)) hh
  have hmem : ∀ w ∈ ({u,t} : Set ℝ), (w,v) ∈ S := by
    intro w hw
    rcases (show w = u ∨ w = t by simpa using hw) with rfl | rfl
    · exact hu
    · exact ht
  have hratio := firstStrip_bondi_outgoing_ratio (D := DB) (De := D)
    (r := r) (re := re) (m := n) (me := RrChainC.firstStripIndex c ε)
    (a := c^2) (ae := (cEps c ε)^2) (L := C) (T := A (t,v))
    (X := A (u,v)) hε hε₁ hB (hscale _ hu).1 (hscale _ hu).2
    (hscale _ ht).1 (hscale _ ht).2 hAu
    (fun w hw => (h _ (hmem w hw)).2.2.1)
    (fun w hw => (h _ (hmem w hw)).2.2.2.1)
    (fun w hw => (h _ (hmem w hw)).2.2.2.2.2.2)
    (h _ hu).2.2.2.2.1 (h _ ht).2.2.2.2.2.1
  exact firstStrip_bondi_kernel_of_ratio hxu hB (h _ hu).1 (h _ ht).2.1
    (div_nonneg (hV t ht).le (hV u hu).le) hratio

/-- At the matching endpoint the landed physical outgoing derivative
upper bound gives a numerator with only the outgoing weight. -/
theorem firstStrip_bondi_matching_outgoing_ratio {n : ℕ} (hn : 4 ≤ n)
    {ε B u t v : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB : 0 < B)
    (hu : |uEps ε| ≤ |u|) (hu₁ : |u| ≤ 1) (ht : |uEps ε| ≤ |t|) (ht₁ : |t| ≤ 1)
    {D DB : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ}
    (hTrace : partialV DB r (t,v) ≤ 3/4) :
    let c := b0c n
    let dv := chartVPartial n (c^2) DB
    let dve := chartVPartial (RrChainC.firstStripIndex c ε) ((cEps c ε)^2) D
    (∀ w ∈ ({u,t} : Set ℝ), 0 < dv r (w,v)) →
    (∀ w ∈ ({u,t} : Set ℝ), 0 < dve re (w,v)) →
    (∀ w ∈ ({u,t} : Set ℝ),
      |Real.log (dve re (w,v)) - Real.log (dv r (w,v))| ≤
        B*ε*(1+Real.log (1 / |w|))) →
    |u|^(c^2+2)/B ≤ dv r (u,v) →
    partialV D re (t,v) / partialV D re (u,v) ≤
      (Real.exp (2*B*(1+Real.log 2)) * ((3/2)*(n:ℝ)) * B) *
        (|b0Vchart n v|^(2*(n:ℝ)-1)/|u|^(c^2+2)) := by
  intro c dv dve hpos hpose hlog hlo
  have hX : 0 < |u|^(c^2+2) :=
    Real.rpow_pos_of_pos ((abs_pos.mpr (uEps_neg hε).ne).trans_le hu) _
  have hUpper : dv r (t,v) ≤ ((3/2)*(n:ℝ)) * |b0Vchart n v|^(2*(n:ℝ)-1) := by
    change (2 * (n:ℝ) * |v|^(c^2)) * partialV DB r (t,v) ≤ _
    rw [← MiscBGB.background_chart_power_weight hn]
    exact (mul_le_mul_of_nonneg_left hTrace (by positivity)).trans_eq (by ring)
  exact firstStrip_bondi_outgoing_ratio hε hε₁ hB hu hu₁ ht ht₁ hX hpos hpose hlog hlo hUpper

end CriticalCollapse.Cond
