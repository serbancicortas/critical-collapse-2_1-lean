module

public import CriticalCollapse.Proofs.RiiEps.RadialRestrictions
public import CriticalCollapse.Proofs.RiiEps.ConeTransfer
public import CriticalCollapse.Proofs.RiiEps.RadialChart

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE1-CIN (source L.2627; RIIE1-CLOSE section 7),
pointwise background-side shift for a single positive-order radial jet.
No scalar order-zero estimate is needed for this step. -/
theorem common_radius_single_jet {a b rhoE rhoB eps B C R : ℝ}
    {fE fB : ℝ → ℝ} {JE : Set ℝ}
    (hab : a < b) (hE : rhoE ∈ Icc a b) (hBmem : rhoB ∈ Icc a b)
    (hfB : ContDiffOn ℝ 3 fB (Icc a b))
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ rho ∈ Icc a b,
      |iteratedDerivWithin k fB (Icc a b) rho| ≤ B)
    (hB0 : 0 ≤ B) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hradius : |rhoE-rhoB| ≤ R*eps)
    {i : ℕ} (hi : i ≤ 2)
    (hpaired : |iteratedDerivWithin i fE JE rhoE-
      (1-eps)*iteratedDerivWithin i fB (Icc a b) rhoB| ≤ C*eps) :
    |iteratedDerivWithin i fE JE rhoE-
      iteratedDerivWithin i fB (Icc a b) rhoE| ≤ (C+B*R+B)*eps := by
  have hs := background_shift hab hE hBmem hfB hB hi
  rw [abs_sub_comm rhoB rhoE] at hs
  have hs' : |iteratedDerivWithin i fB (Icc a b) rhoB-
      iteratedDerivWithin i fB (Icc a b) rhoE| ≤ B*R*eps :=
    hs.trans (by nlinarith only [mul_le_mul_of_nonneg_left hradius hB0])
  have hv := hB i (by omega) rhoE hE
  have hscale : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]
    linarith
  let X := iteratedDerivWithin i fE JE rhoE
  let Y := iteratedDerivWithin i fB (Icc a b) rhoB
  let Z := iteratedDerivWithin i fB (Icc a b) rhoE
  have ht : |X-Z| ≤ |X-(1-eps)*Y|+|(1-eps)*(Y-Z)|+|eps*Z| := by
    calc
      _ = |(X-(1-eps)*Y)+(1-eps)*(Y-Z)-eps*Z| := by congr 1; ring
      _ ≤ |(X-(1-eps)*Y)+(1-eps)*(Y-Z)|+|eps*Z| := abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (X-(1-eps)*Y) ((1-eps)*(Y-Z))]
  have hterm : |(1-eps)*(Y-Z)| ≤ B*R*eps := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hscale (abs_nonneg _)).trans
      (by simpa only [one_mul] using hs')
  have hlast : |eps*Z| ≤ eps*B := by
    rw [abs_mul,abs_of_nonneg he0]
    exact mul_le_mul_of_nonneg_left hv he0
  dsimp only [X,Y,Z] at ht hterm hlast
  linarith

/-- Graph node RIIE1-CIN (source L.2627; review C-BG), radial value
propagation. A common-radius first derivative bound and one scalar value
control order zero on the entire epsilon radial interval. Both derivative
domains and their endpoints are identified inside the proof. Integration
stays inside the epsilon interval; the fixed background is used for shifts. -/
theorem radial_value_from_first_jet {a b c d x0 C D eps : ℝ}
    {fE fB : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    (hfE : ContDiffOn ℝ 1 fE (Icc c d))
    (hfB : ContDiffOn ℝ 3 fB (Icc a b))
    (hx0 : x0 ∈ Icc c d) (heps : 0 ≤ eps) (hD : 0 ≤ D)
    (hanchor : |fE x0-fB x0| ≤ C*eps)
    (hjet : ∀ rho ∈ Icc c d,
      |iteratedDerivWithin 1 fE (Icc c d) rho-
        iteratedDerivWithin 1 fB (Icc a b) rho| ≤ D*eps) :
    ∀ rho ∈ Icc c d,
      |fE rho-fB rho| ≤ (C+D*(b-a))*eps := by
  have hdiff : ∀ rho ∈ Icc c d,
      HasDerivWithinAt (fun x => fE x-fB x)
        (derivWithin fE (Icc c d) rho-derivWithin fB (Icc c d) rho)
        (Icc c d) rho := by
    intro rho hrho
    exact ((hfE.differentiableOn (by norm_num) rho hrho).hasDerivWithinAt).sub
      (((hfB.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).mono hsub).differentiableOn
        (by norm_num) rho hrho).hasDerivWithinAt
  have hbound : ∀ rho ∈ Icc c d,
      ‖derivWithin fE (Icc c d) rho-derivWithin fB (Icc c d) rho‖ ≤ D*eps := by
    intro rho hrho
    have hrestrict := radial_restriction_jets (k := 3) hcd hab hsub hfB 1 (by norm_num) rho hrho
    simpa only [Real.norm_eq_abs,iteratedDerivWithin_one,← hrestrict] using hjet rho hrho
  intro rho hrho
  have hspan : |rho-x0| ≤ b-a := by
    have hx := hsub hx0
    have hy := hsub hrho
    exact abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩
  have hmove := (convex_Icc c d).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound hx0 hrho
  simp only [Real.norm_eq_abs] at hmove
  have hmove' := hmove.trans (mul_le_mul_of_nonneg_left hspan (mul_nonneg hD heps))
  calc
    |fE rho-fB rho| = |((fE rho-fB rho)-(fE x0-fB x0))+(fE x0-fB x0)| := by ring_nf
    _ ≤ |(fE rho-fB rho)-(fE x0-fB x0)|+|fE x0-fB x0| := abs_add_le _ _
    _ ≤ (C+D*(b-a))*eps := by nlinarith only [hmove',hanchor]

/-- Graph node RIIE1-CIN (source L.2627; review C-BG), canonical radial
assembly. Paired jets at orders one and two, a curve value and a radius
error imply common-radius convergence through order two. Scalar order
zero is derived by integrating the common-radius first derivative along
the epsilon radial interval. No chart-factor or scalar transport estimate
is assumed. This helper uses local estimates; it is not a substitute for
the full graph predecessor interfaces. The cutoff and constant precede
all epsilon fields and coordinate endpoints. -/
theorem first_cone_from_paired_radial_jets
    {a b d epsIn C0 Cp Cr : ℝ} {fB : ℝ → ℝ}
    (hab : a < b) (hd : 0 < d) (hepsIn : 0 < epsIn)
    (hC0 : 0 ≤ C0) (hCp : 0 ≤ Cp) (hCr : 0 ≤ Cr)
    (hfB : ContDiffOn ℝ 3 fB (Icc a b)) :
    ∃ epsStar > 0, epsStar ≤ epsIn ∧ ∃ K > 0,
      ∀ (eps l r : ℝ) (RE FE RB : ℝ → ℝ),
        0 ≤ eps → eps ≤ epsStar → l < r →
        ContDiffOn ℝ 3 RE (Icc l r) → ContDiffOn ℝ 3 FE (Icc l r) →
        (∀ v ∈ Icc l r, 0 < derivWithin RE (Icc l r) v) →
        (∀ v ∈ Icc l r, a+d ≤ RB v ∧ RB v ≤ b-d) →
        (∀ v ∈ Icc l r, |RE v-RB v| ≤ Cr*eps) →
        |FE l-(1-eps)*fB (RB l)| ≤ C0*eps →
        let JE := RE '' Icc l r
        let fE := FE ∘ Function.invFunOn RE (Icc l r)
        (∀ v ∈ Icc l r, ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
          |iteratedDerivWithin i fE JE (RE v)-
            (1-eps)*iteratedDerivWithin i fB (Icc a b) (RB v)| ≤ Cp*eps) →
        JE ⊆ Icc a b ∧ ContDiffOn ℝ 3 fE JE ∧
        ∀ rho ∈ JE, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i fE JE rho-
            iteratedDerivWithin i fB (Icc a b) rho| ≤ K*eps := by
  obtain ⟨B,hB,hjets⟩ := background_jet_bound hab hfB
  let D := Cp+B*Cr+B
  let A := C0+B*Cr+B
  let E := min epsIn (min 1 (d/(2*(Cr+1))))
  let K := A+D*(b-a)+D+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨E,by dsimp [E]; positivity,min_le_left _ _,K,hK,?_⟩
  intro eps l r RE FE RB heps hepsE hlr hRE hFE hpos hmargin hradius hcurve
  dsimp only
  intro hpaired
  have heps1 : eps ≤ 1 := hepsE.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hinside (v : ℝ) (hv : v ∈ Icc l r) : RE v ∈ Icc a b ∧ RB v ∈ Icc a b := by
    have hm : eps ≤ min epsIn (min 1 (d/(2*(Cr+0+1)))) := by
      simpa only [add_zero] using hepsE
    have hr : |RE v-RB v| ≤ Cr*eps+0*eps^2 := by simpa only [zero_mul,add_zero] using hradius v hv
    have hh := radius_margin hd hCr (show (0 : ℝ) ≤ 0 from le_rfl) heps hm (hmargin v hv) hr
    exact ⟨hh.2.2.1,hh.2.2.2.1⟩
  obtain ⟨hends,hmap,_hinv,hfE,hpull⟩ := radial_compact_chart hlr hRE hFE hpos
  have hmono : StrictMonoOn RE (Icc l r) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc l r) hRE.continuousOn
      (fun v hv => ((hRE.differentiableOn (by norm_num) v
        (interior_subset hv)).hasDerivWithinAt).mono interior_subset)
      (fun v hv => hpos v (interior_subset hv))
  have himage : RE '' Icc l r = Icc (RE l) (RE r) :=
    hRE.continuousOn.image_Icc_of_monotoneOn hlr.le hmono.monotoneOn
  have hsub : RE '' Icc l r ⊆ Icc a b := by
    rintro rho ⟨v,hv,rfl⟩
    exact (hinside v hv).1
  have hjet : ∀ rho ∈ RE '' Icc l r, ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      |iteratedDerivWithin i (FE ∘ Function.invFunOn RE (Icc l r))
          (RE '' Icc l r) rho-iteratedDerivWithin i fB (Icc a b) rho| ≤ D*eps := by
    rintro rho ⟨v,hv,rfl⟩ i hi hi2
    exact common_radius_single_jet hab (hinside v hv).1 (hinside v hv).2 hfB
      hjets hB.le heps heps1 (hradius v hv) hi2 (hpaired v hv i hi hi2)
  have hlmem : l ∈ Icc l r := ⟨le_rfl,hlr.le⟩
  have hanchor : |(FE ∘ Function.invFunOn RE (Icc l r)) (RE l)-fB (RE l)| ≤ A*eps := by
    have hcurve' : |iteratedDerivWithin 0 (FE ∘ Function.invFunOn RE (Icc l r))
        (RE '' Icc l r) (RE l)-(1-eps)*iteratedDerivWithin 0 fB (Icc a b) (RB l)| ≤ C0*eps := by
      have hpull' := hpull hlmem
      change (FE ∘ Function.invFunOn RE (Icc l r)) (RE l) = FE l at hpull'
      simpa only [iteratedDerivWithin_zero,hpull'] using hcurve
    exact common_radius_single_jet hab (hinside l hlmem).1 (hinside l hlmem).2 hfB
      hjets hB.le heps heps1 (hradius l hlmem) (i := 0) (by omega) hcurve'
  have hvalue : ∀ rho ∈ Icc (RE l) (RE r),
      |(FE ∘ Function.invFunOn RE (Icc l r)) rho-fB rho| ≤ (A+D*(b-a))*eps := by
    apply radial_value_from_first_jet hab hends (by rwa [← himage])
      (hfE.of_le (by norm_num)) hfB (show RE l ∈ Icc (RE l) (RE r) from ⟨le_rfl,hends.le⟩)
      heps hD hanchor
    intro rho hrho
    simpa only [himage] using hjet rho (by rwa [himage]) 1 le_rfl (by omega)
  refine ⟨hsub,by simpa only [himage] using hfE,?_⟩
  intro rho hrho i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [iteratedDerivWithin_zero]
    exact (hvalue rho (by rwa [← himage])).trans (by
      have hAK : A+D*(b-a) ≤ K := by dsimp [K]; linarith
      exact mul_le_mul_of_nonneg_right hAK heps)
  · exact (hjet rho hrho i hi0 hi).trans (by
      have hDK : D ≤ K := by
        dsimp [K]
        nlinarith only [hA,mul_nonneg hD (sub_nonneg.mpr hab.le)]
      exact mul_le_mul_of_nonneg_right hDK heps)

end CriticalCollapse.RiiEps
