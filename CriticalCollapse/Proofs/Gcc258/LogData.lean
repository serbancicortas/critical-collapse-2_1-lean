module

public import CriticalCollapse.Proofs.Bnc255.Root
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 GtCt14 Bnc238
open scoped ContDiff

/-- and arXiv v1 L.2435: the epsilon-dependent
prescribed centre datum, with c_epsilon=(1-epsilon)c. -/
noncomputable def bncCentreDatum (c ε : ℝ) (t : ℝ) : ℝ :=
  -((1-ε)*c)*Real.log (-t)

/--: the explicit uniform C² datum bound on the compact
parameter interval with lower endpoint epsilon_a. -/
noncomputable def bncA2 (c εa : ℝ) : ℝ :=
  c*((1+1/εa)*Real.log 2+(2:ℝ)^(1+1/εa)+(4:ℝ)^(1+1/εa))

/--: the explicit uniform C³ datum bound on that same
compact parameter interval. -/
noncomputable def bncA3 (c εa : ℝ) : ℝ :=
  bncA2 c εa+2*c*(8:ℝ)^(1+1/εa)

/-- Graph node BNC09-01S, datum preparation:
all derivatives of the prescribed logarithmic profile are actual
within-interval derivatives, including both endpoints. -/
theorem bnc0901S_logJets {t₀ δ q : ℝ} (hδ : 0 < δ) (hneg : t₀+δ < 0) :
    ∀ j ≤ 3, EqOn (iteratedDerivWithin j (fun t => -q*Real.log (-t)) (Icc t₀ (t₀+δ)))
      (fun t => match j with
        | 0 => -q*Real.log (-t)
        | 1 => -q/t
        | 2 => q/t^2
        | _ => -2*q/t^3) (Icc t₀ (t₀+δ)) := by
  let g : ℕ → ℝ → ℝ := fun j t => match j with
    | 0 => -q*Real.log (-t)
    | 1 => -q/t
    | 2 => q/t^2
    | _ => -2*q/t^3
  apply iteratedDerivWithin_eqOn_of_chain (uniqueDiffOn_Icc (by linarith)) g (fun _ _ => rfl)
  intro j hj t ht
  have hn : t ≠ 0 := (lt_of_le_of_lt ht.2 hneg).ne
  interval_cases j
  · change HasDerivWithinAt (fun t => -q*Real.log (-t)) (-q/t) (Icc t₀ (t₀+δ)) t
    have H := (((hasDerivAt_id t).neg.log (neg_ne_zero.mpr hn)).const_mul (-q)).hasDerivWithinAt
      (s := Icc t₀ (t₀+δ))
    convert H using 1
    · funext x
      rfl
    · dsimp
      ring
  · change HasDerivWithinAt (fun t => -q/t) (q/t^2) (Icc t₀ (t₀+δ)) t
    have H := ((hasDerivAt_const t (-q)).div (hasDerivAt_id t) hn).hasDerivWithinAt
      (s := Icc t₀ (t₀+δ))
    convert H using 1
    · funext x
      rfl
    · dsimp
      ring
  · change HasDerivWithinAt (fun t => q/t^2) (-2*q/t^3) (Icc t₀ (t₀+δ)) t
    have H := ((hasDerivAt_const t q).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 hn)).hasDerivWithinAt
      (s := Icc t₀ (t₀+δ))
    convert H using 1
    · funext x
      rfl
    · dsimp
      field_simp
      ring

/-- Graph node BNC09-01S, datum preparation:
the logarithmic centre datum is classically smooth on every closed negative
interval, in the agreed ContDiffOn convention. -/
theorem bnc0901S_logRegular {t₀ δ c ε : ℝ} (hneg : t₀+δ < 0) :
    ContDiffOn ℝ ∞ (bncCentreDatum c ε) (Icc t₀ (t₀+δ)) := by
  have hId : ContDiffOn ℝ ∞ (fun t : ℝ => -t) (Icc t₀ (t₀+δ)) := contDiffOn_id.neg
  have hlog := hId.log (fun t ht => neg_ne_zero.mpr (lt_of_le_of_lt ht.2 hneg).ne)
  exact contDiffOn_const.mul hlog

/-- Graph node BNC09-01S, datum preparation:
quantitative logarithmic C²/C³ bounds from the compact distance to zero.
The next specialization identifies B with 2^(1+1/epsilon_a). -/
theorem bnc0901S_logNorms_of_gap {t₀ δ q c B : ℝ} (hδ : 0 < δ)
    (hB : 1 ≤ B) (hc : 0 ≤ c) (hq : |q| ≤ c)
    (hgap : ∀ t ∈ Icc t₀ (t₀+δ), 0 < -t ∧ -t ≤ 1 ∧ 1/B ≤ -t) :
    fC2Norm t₀ δ (fun t => -q*Real.log (-t)) ≤ c*(Real.log B+B+B^2) ∧
      fC3Norm t₀ δ (fun t => -q*Real.log (-t)) ≤ c*(Real.log B+B+B^2)+2*c*B^3 := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hneg : t₀+δ < 0 := by
    have H := (hgap (t₀+δ) ⟨by linarith,le_rfl⟩).1
    linarith
  have hnorm : ∀ j ≤ 3, ∀ t ∈ Icc t₀ (t₀+δ),
      |iteratedDerivWithin j (fun t => -q*Real.log (-t)) (Icc t₀ (t₀+δ)) t| ≤
        if j ≤ 2 then c*(Real.log B+B+B^2) else c*(Real.log B+B+B^2)+2*c*B^3 := by
    intro j hj t ht
    obtain ⟨htp,ht1,htB⟩ := hgap t ht
    have htn : t < 0 := by linarith
    have hi : 1/(-t) ≤ B := by
      apply (div_le_iff₀ htp).2
      have := (div_le_iff₀ hBp).mp htB
      linarith
    have hlog : |Real.log (-t)| ≤ Real.log B := by
      have H := Real.log_le_log (div_pos zero_lt_one hBp) htB
      rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) hBp.ne',Real.log_one,zero_sub] at H
      rw [abs_of_nonpos (Real.log_nonpos htp.le ht1)]
      linarith
    have h0 : |-q*Real.log (-t)| ≤ c*Real.log B := by
      rw [abs_mul,abs_neg]
      exact mul_le_mul hq hlog (abs_nonneg _) hc
    have h1 : |-q/t| ≤ c*B := by
      rw [abs_div,abs_neg,abs_of_neg htn]
      calc |q|/(-t) = |q| * (1/(-t)) := by ring
           _ ≤ c*B := mul_le_mul hq hi (by positivity) hc
    have h2 : |q/t^2| ≤ c*B^2 := by
      rw [abs_div,abs_pow,abs_of_neg htn]
      calc |q|/(-t)^2 = |q| * (1/(-t))^2 := by ring
           _ ≤ c*B^2 := by gcongr
    have h3 : |-2*q/t^3| ≤ 2*c*B^3 := by
      rw [abs_div,abs_mul,abs_neg,abs_two,abs_pow,abs_of_neg htn]
      calc 2*|q|/(-t)^3 = 2*|q| * (1/(-t))^3 := by ring
           _ ≤ 2*c*B^3 := by gcongr
    rw [bnc0901S_logJets hδ hneg j hj ht]
    interval_cases j
    · change |-q*Real.log (-t)| ≤ c*(Real.log B+B+B^2)
      nlinarith [mul_nonneg hc hBp.le,mul_nonneg hc (sq_nonneg B)]
    · change |-q/t| ≤ c*(Real.log B+B+B^2)
      nlinarith [mul_nonneg hc hlogB,mul_nonneg hc (sq_nonneg B)]
    · change |q/t^2| ≤ c*(Real.log B+B+B^2)
      nlinarith [mul_nonneg hc hlogB,mul_nonneg hc hBp.le]
    · change |-2*q/t^3| ≤ c*(Real.log B+B+B^2)+2*c*B^3
      nlinarith [mul_nonneg hc hlogB,mul_nonneg hc hBp.le,mul_nonneg hc (sq_nonneg B)]
  refine ⟨fC2Norm_le_of_pointwise (by positivity) (fun j hj t ht => ?_),?_⟩
  · simpa only [ite_eq_left hj] using hnorm j (by omega) t ht
  · unfold fC3Norm Flat.flatIntervalCmNorm Flat.flatIntervalOrderSemi
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine iSup_le fun j => iSup_le fun t => iSup_le fun ht => ?_
    apply ENNReal.ofReal_le_ofReal
    have H := hnorm j.1 (by omega) t ht
    split_ifs at H <;> nlinarith [show 0 ≤ 2*c*B^3 by positivity]

/-- Graph node BNC09-01S, explicit compact-family datum bounds
: the stated A2 and A3 bounds hold on every admissible
negative data interval, for the source's small epsilon range. The explicit
epsilon<=1 binder is retained here for the family-cutoff audit. -/
theorem bnc0901S_datumBounds_smallParameters {c εa ε uIn α s : ℝ}
    (hc : 0 ≤ c) (hεa : 0 < εa) (hεaε : εa ≤ ε) (hε1 : ε ≤ 1)
    (huIn : |uIn| < 1) (hs : 0 < s) (hα : uIn ≤ α) (hαs : α+s ≤ Elem.uEps ε/2) :
    ContDiffOn ℝ 3 (bncCentreDatum c ε) (Icc α (α+s)) ∧
      fC2Norm α s (bncCentreDatum c ε) ≤ bncA2 c εa ∧
      fC3Norm α s (bncCentreDatum c ε) ≤ bncA3 c εa := by
  have hε : 0 < ε := hεa.trans_le hεaε
  let B : ℝ := (2:ℝ)^(1+1/εa)
  have hB : 1 ≤ B := Real.one_le_rpow (by norm_num) (by positivity)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hu : Elem.uEps ε ≤ Elem.uEps εa :=
    Elem.bn01_strictAntiOn.antitoneOn hεa hε hεaε
  have hprod : B*((2:ℝ)^(-(1/εa))/2) = 1 := by
    dsimp only [B]
    rw [← mul_div_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      show 1+1/εa+ -(1/εa) = 1 by ring,Real.rpow_one]
    norm_num
  have hinv : 1/B = (2:ℝ)^(-(1/εa))/2 := by
    apply (div_eq_iff hBp.ne').2
    linarith only [hprod]
  have hgap : ∀ t ∈ Icc α (α+s), 0 < -t ∧ -t ≤ 1 ∧ 1/B ≤ -t := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt (hαs.trans_lt (by linarith [Elem.uEps_neg hε]))
    refine ⟨by linarith,by linarith [(abs_lt.mp huIn).1,ht.1],?_⟩
    rw [hinv]
    have H := ht.2.trans hαs
    unfold Elem.uEps at hu
    unfold Elem.uEps at H
    linarith
  have hq : |(1-ε)*c| ≤ c := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hc)]
    nlinarith
  have H := bnc0901S_logNorms_of_gap hs hB hc hq hgap
  have hlog : Real.log B = (1+1/εa)*Real.log 2 := Real.log_rpow (by norm_num) _
  have h2 : B^2 = (4:ℝ)^(1+1/εa) := by
    dsimp only [B]
    calc ((2:ℝ)^(1+1/εa))^2 = (2:ℝ)^((1+1/εa)*2) := by
          rw [Real.rpow_mul (by norm_num),Real.rpow_two]
         _ = (4:ℝ)^(1+1/εa) := by
          rw [mul_comm,Real.rpow_mul (by norm_num),Real.rpow_two]
          norm_num
  have h3 : B^3 = (8:ℝ)^(1+1/εa) := by
    dsimp only [B]
    calc ((2:ℝ)^(1+1/εa))^3 = (2:ℝ)^((1+1/εa)*3) := by
          rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
          norm_num
         _ = (8:ℝ)^(1+1/εa) := by
          rw [mul_comm,Real.rpow_mul (by norm_num)]
          norm_num
  have hneg : α+s < 0 := hαs.trans_lt (by linarith [Elem.uEps_neg hε])
  refine ⟨(bnc0901S_logRegular hneg).of_le (by norm_num),?_,?_⟩
  · change fC2Norm α s (fun t => -((1-ε)*c)*Real.log (-t)) ≤ bncA2 c εa
    simpa only [bncA2,hlog,h2,B] using H.1
  · change fC3Norm α s (fun t => -((1-ε)*c)*Real.log (-t)) ≤ bncA3 c εa
    simpa only [bncA3,bncA2,hlog,h2,h3,B] using H.2

end CriticalCollapse.Gcc258
