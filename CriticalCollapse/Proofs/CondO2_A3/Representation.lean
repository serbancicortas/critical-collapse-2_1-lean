module

public import CriticalCollapse.Proofs.CondO2_A3.Estimates

@[expose] public section

namespace CriticalCollapse.Cond.O2A3

open Set MeasureTheory O2Chain

theorem logDivide_bound {s x : ℝ} (hs : 0 < s) (hsx : s ≤ x) (hx1 : x ≤ 1) :
    |Real.log (s / x)| ≤ ell s := by
  rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hs.le (hs.trans_le hsx).le)
    ((div_le_one (hs.trans_le hsx)).mpr hsx))]
  rw [Real.log_div hs.ne' (hs.trans_le hsx).ne']
  unfold ell
  simp only [one_div, Real.log_inv]
  linarith [Real.log_nonpos (hs.trans_le hsx).le hx1]

theorem representationEstimate {a x y q qe η ε K N rate B CJ Cw : ℝ}
    {g ge J Q Je Qe : ℝ → ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hx1 : x ≤ 1) (hy : 0 < y) (hyx : y ≤ a)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hdiff : |(qe - q) * (qe + 2)| ≤ 6 * ε)
    (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 ≤ ε)
    (hK : 0 < K) (hgeom : y / x ≤ K * x) (hcap : ε * ell y ≤ N) (hN : 0 ≤ N)
    (hRate : 0 < rate) (hB : 0 < B) (hCJ : 0 ≤ CJ) (hCw : 0 ≤ Cw)
    (hg : ContinuousOn g (Icc a x)) (hge : ContinuousOn ge (Icc a x))
    (hJ : ContinuousOn J (Icc a x)) (hQ : ContinuousOn Q (Icc a x))
    (hJe : ContinuousOn Je (Icc a x)) (hQe : ContinuousOn Qe (Icc a x))
    (hdata : ∀ s ∈ Icc a x, g s ∈ Icc (B⁻¹ * s ^ (-(q * (qe + 1))))
        (B * s ^ (-(q * (qe + 1)))) ∧ 0 < ge s ∧
      |Real.log (ge s / g s)| ≤ B * ε * ell s)
    (hJQ : ∀ s ∈ Icc a x, |J s| + |Q s| ≤ B)
    (hF : ∀ s ∈ Icc a x, |(Je s - Qe s) - (J s - Q s)| ≤ CJ * ε)
    (haY : a ^ (q * (qe + 2)) ≤ K * y ^ q) :
    let k := q * (qe + 2)
    let ke := qe * (qe + 2)
    let F := fun s => Real.exp (J s - Q s)
    let Fe := fun s => Real.exp (Je s - Qe s)
    let w := fun s => rate * s * g s * s ^ k / F s
    let we := fun s => rate * s * ge s * s ^ ke / Fe s
    let W := ∫ s in a..x, w s
    let We := ∫ s in a..x, we s
    let R := F x / (x ^ k * g x) * (a ^ k + W)
    let Re := Fe x / (x ^ ke * ge x) * (a ^ ke + We)
    let D := 6 + 2 * (B + CJ)
    let S := D * N
    let P := B * Real.exp B
    let m := rate * B⁻¹ * Real.exp (-B)
    let M := rate * B * Real.exp B
    let I := Real.exp (2 * S) * D * (1 + M / m / (1 + q + 1))
    a ^ k / (a ^ k + W) ≤ Cw * min 1 (y ^ q / x ^ (q + 2)) →
    |Re - R| ≤
      (Real.exp S * (P * K * D * (2 + |Real.log K|) + P * M * I) / η) * ε *
        ((y / x) ^ (q - η) + x ^ (2 - η)) ∧
    |Real.log (Re / R)| ≤
      (Real.exp (2 * S) * (Cw * D * (1 + 3 / q) + I)) * ε * ell x := by
  intro k ke F Fe w we W We R Re D S P m M I hweight
  have hx := ha.trans_le hax
  have hxx : x ∈ Icc a x := ⟨hax, le_rfl⟩
  have hs0 (s : ℝ) (hs : s ∈ Icc a x) : 0 < s := ha.trans_le hs.1
  have hgs (s : ℝ) (hs : s ∈ Icc a x) : 0 < g s :=
    (mul_pos (inv_pos.mpr hB) (Real.rpow_pos_of_pos (hs0 s hs) _)).trans_le (hdata s hs).1.1
  let delta := fun s => (Je s - Qe s) - (J s - Q s)
  let gamma := fun s => Real.log (ge s / g s)
  let f := (ke - k) * Real.log (a / x) + delta x - gamma x
  let z := fun s => (ke - k) * Real.log (s / x) + delta x - delta s + gamma s - gamma x
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS : 0 ≤ S := mul_nonneg hD hN
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hC (s : ℝ) (hs : s ∈ Icc a x) :
      |(ke - k) * Real.log (s / x)| ≤ 6 * ε * ell s := by
    have heq : ke - k = (qe - q) * (qe + 2) := by dsimp [ke, k]; ring
    rw [abs_mul, heq]
    exact mul_le_mul hdiff
      (logDivide_bound (hs0 s hs) hs.2 hx1) (abs_nonneg _) (by positivity)
  have hδ (s : ℝ) (hs : s ∈ Icc a x) : |delta s| ≤ CJ * ε * ell s := by
    exact (hF s hs).trans (le_mul_of_one_le_right (by positivity)
      (one_le_ell (hs0 s hs) (hs.2.trans hx1)))
  have hδx (s : ℝ) (hs : s ∈ Icc a x) : |delta x| ≤ CJ * ε * ell s :=
    (hδ x hxx).trans (mul_le_mul_of_nonneg_left (ell_antitone (hs0 s hs) hs.2) (by positivity))
  have hγx (s : ℝ) (hs : s ∈ Icc a x) : |gamma x| ≤ B * ε * ell s :=
    (hdata x hxx).2.2.trans (mul_le_mul_of_nonneg_left (ell_antitone (hs0 s hs) hs.2) (by positivity))
  have hz (s : ℝ) (hs : s ∈ Icc a x) : |z s| ≤ D * ε * ell s := by
    dsimp [z, D]
    calc
      _ ≤ |(ke - k) * Real.log (s / x)| + |delta x| + |delta s| + |gamma s| + |gamma x| :=
        ((abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans
          (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _))
      _ ≤ _ := by linarith only [hC s hs, hδx s hs, hδ s hs, (hdata s hs).2.2, hγx s hs]
  have hf : |f| ≤ D * ε * ell y := by
    have has : a ∈ Icc a x := ⟨le_rfl, hax⟩
    have hsum : |f| ≤ |(ke - k) * Real.log (a / x)| + |delta x| + |gamma x| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    have hDy : 0 ≤ (B + CJ) * ε * ell a :=
      mul_nonneg (by positivity) (zero_le_one.trans (one_le_ell ha (hax.trans hx1)))
    apply hsum.trans
    calc
      _ ≤ D * ε * ell a := by dsimp [D]; linarith only [hC a has, hδx a has, hγx a has, hDy]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ell_antitone hy hyx) (by positivity)
  have hfS : |f| ≤ S := hf.trans (by dsimp [S]; nlinarith only [mul_le_mul_of_nonneg_left hcap hD])
  have hzS : D * ε * ell a ≤ S :=
    (mul_le_mul_of_nonneg_left (ell_antitone hy hyx) (by positivity)).trans
      (by dsimp [S]; nlinarith only [mul_le_mul_of_nonneg_left hcap hD])
  have hFc : ContinuousOn F (Icc a x) := Real.continuous_exp.comp_continuousOn (hJ.sub hQ)
  have hw : ContinuousOn w (Icc a x) :=
    (((continuousOn_id.const_mul rate).mul hg).mul
      (continuousOn_id.rpow_const (fun s hs => Or.inl (hs0 s hs).ne'))).div hFc
        (fun s _ => (Real.exp_pos (J s - Q s)).ne')
  have hzcont : ContinuousOn z (Icc a x) := by
    have hd := (hJe.sub hQe).sub (hJ.sub hQ)
    have hγ := (hge.div hg (fun s hs => (hgs s hs).ne')).log
      (fun s hs => (div_pos (hdata s hs).2.1 (hgs s hs)).ne')
    have hl := (continuousOn_id.div_const x).log (fun s hs => (div_pos (hs0 s hs) hx).ne')
    exact ((((hl.const_mul (ke - k)).add continuousOn_const).sub hd).add hγ).sub continuousOn_const
  have hW (s : ℝ) (hs : s ∈ Icc a x) : m * s ^ (1 + q) ≤ w s ∧ w s ≤ M * s ^ (1 + q) := by
    have h := o2M2_sourceWeight_comparable s q qe rate B B (g s) (J s) (Q s)
      (hs0 s hs) hRate hB (hdata s hs).1.1 (hdata s hs).1.2 (hJQ s hs)
    have heq : -(J s - Q s) = -J s + Q s := by ring
    simpa only [w, F, k, m, M, div_eq_mul_inv, ← Real.exp_neg, heq] using h
  obtain ⟨hW0, hWupper, i, hi, hiS, hiell⟩ := integralFactor ha hax hx1 hq.le hm hM hD hε hS hw
    hzcont (fun s hs => (hW s hs).1) (fun s hs => (hW s hs).2) hz hzS
  let pref := F x / (x ^ k * g x)
  let prefe := Fe x / (x ^ ke * ge x)
  let A := pref * a ^ k
  let H := pref * W
  have hpref : 0 < pref := div_pos (Real.exp_pos _) (mul_pos (Real.rpow_pos_of_pos hx _) (hgs x hxx))
  have hA : 0 < A := mul_pos hpref (Real.rpow_pos_of_pos ha _)
  have hH : 0 ≤ H := mul_nonneg hpref.le hW0
  have hR : R = A + H := by dsimp [R, A, H, pref]; ring
  have hprefUpper : pref ≤ P * x ^ (-q) := by
    have hFx : F x ≤ Real.exp B := by
      apply Real.exp_le_exp.mpr
      linarith only [hJQ x hxx, le_abs_self (J x), neg_le_abs (Q x)]
    have hprod : x ^ k * (B⁻¹ * x ^ (-(q * (qe + 1)))) = B⁻¹ * x ^ q := by
      rw [← mul_left_comm, ← Real.rpow_add hx]
      congr 2
      dsimp [k]
      ring
    calc
      pref ≤ Real.exp B / (x ^ k * (B⁻¹ * x ^ (-(q * (qe + 1))))) := by
        apply div_le_div₀ (Real.exp_pos _).le hFx (by positivity)
        exact mul_le_mul_of_nonneg_left (hdata x hxx).1.1 (by positivity)
      _ = _ := by
        rw [hprod, Real.rpow_neg hx.le]
        dsimp [P]
        field_simp
  have hAs : A ≤ P * K * (y / x) ^ q := by
    calc
      A ≤ (P * x ^ (-q)) * (K * y ^ q) := by dsimp [A]; gcongr
      _ = _ := by rw [Real.div_rpow hy.le hx.le, Real.rpow_neg hx.le]; ring
  have hHs : H ≤ P * M * x ^ (2 : ℝ) := by
    calc
      H ≤ (P * x ^ (-q)) * (M * x ^ (q + 2)) := by dsimp [H]; gcongr
      _ = P * M * (x ^ (-q) * x ^ (q + 2)) := by ring
      _ = _ := by rw [← Real.rpow_add hx, show -q + (q + 2) = 2 by ring]
  have hfactor : A / (A + H) = a ^ k / (a ^ k + W) := by
    dsimp [A, H]
    rw [← mul_add, mul_div_mul_left _ _ hpref.ne']
  have hrpow (s : ℝ) (hs : 0 < s) :
      Real.exp ((ke - k) * Real.log (s / x)) = s ^ ke / s ^ k * (x ^ k / x ^ ke) := by
    rw [mul_comm (ke - k), ← Real.rpow_def_of_pos (div_pos hs hx),
      Real.div_rpow hs.le hx.le, Real.rpow_sub hs, Real.rpow_sub hx]
    field_simp
  have hdelta (s : ℝ) : Real.exp (delta s) = Fe s / F s := by
    dsimp [delta, F, Fe]
    rw [Real.exp_sub]
  have hgamma (s : ℝ) (hs : s ∈ Icc a x) : Real.exp (gamma s) = ge s / g s :=
    Real.exp_log (div_pos (hdata s hs).2.1 (hgs s hs))
  have hAe : A * Real.exp f = prefe * a ^ ke := by
    dsimp only [A, f]
    rw [Real.exp_sub, Real.exp_add, hrpow a ha, hdelta x, hgamma x hxx]
    have hg0 := hgs x hxx
    have hge0 := (hdata x hxx).2.1
    have hF0 : 0 < F x := Real.exp_pos _
    have hpk := Real.rpow_pos_of_pos hx k
    have hpke := Real.rpow_pos_of_pos hx ke
    have hpak := Real.rpow_pos_of_pos ha k
    dsimp only [pref, prefe]
    field_simp
  have hwe (s : ℝ) (hs : s ∈ Icc a x) : pref * (w s * Real.exp (z s)) = prefe * we s := by
    dsimp only [z]
    rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_add, hrpow s (hs0 s hs),
      hdelta x, hdelta s, hgamma s hs, hgamma x hxx]
    have hg0 := hgs x hxx
    have hge0 := (hdata x hxx).2.1
    have hgs0 := hgs s hs
    have hges0 := (hdata s hs).2.1
    have hFx0 : 0 < F x := Real.exp_pos _
    have hFs0 : 0 < F s := Real.exp_pos _
    have hFes0 : 0 < Fe s := Real.exp_pos _
    have hpk := Real.rpow_pos_of_pos hx k
    have hpke := Real.rpow_pos_of_pos hx ke
    have hpsk := Real.rpow_pos_of_pos (hs0 s hs) k
    dsimp only [pref, prefe, w, we]
    field_simp
  have hHe : H * Real.exp i = prefe * We := by
    dsimp only [H]
    rw [mul_assoc, ← hi, ← intervalIntegral.integral_const_mul]
    dsimp only [We]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rwa [uIcc_of_le hax]
  have hRe : Re = A * Real.exp f + H * Real.exp i := by
    rw [hAe, hHe]
    dsimp only [Re, prefe]
    ring
  rw [hRe, hR]
  exact compareSums hx hx1 hy (hyx.trans hax) hq hq1 hη hη1 hε hK hgeom hA hH hS
    (by positivity) (by positivity) hD hI hCw hAs hHs hfS hiS hf hiell
    (by rwa [hfactor])

end CriticalCollapse.Cond.O2A3
