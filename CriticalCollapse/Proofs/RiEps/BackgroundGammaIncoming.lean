module

public import CriticalCollapse.Proofs.RiEps.BackgroundGammaLogIncoming
public import CriticalCollapse.Proofs.RiEps.GammaPureUWeights
public import CriticalCollapse.Proofs.RiEps.GammaSecondUWeights
public import CriticalCollapse.Proofs.RiEps.GammaCoefficientFirstU

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Substitute the weighted scalar coefficient jets in the third-order
incoming gamma identities. -/
private theorem gammaIncoming_of_backgroundRows (B M : ℝ) (hB : 0 ≤ B) (hM : 0 < M) (hB1 : 1 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ} {L : ℝ},
      IsDoubleNullSolution 3 L D O r f →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) → ∀ {p : ℝ × ℝ}, p ∈ D →
      ∀ {u v X a : ℝ}, 0 < u → u ≤ 1 → 0 < v → 1 ≤ X → X = u/v → 0 ≤ a →
      0 ≤ r p → r p ≤ u → |partialU D r p| ≤ 1 →
      r p*u*a ≤ B → a*u^2 ≤ B → (r p)^2*a ≤ M →
      let w := u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)
      w = 1/u*X^(1/2:ℝ) →
      |partialV D f p| ≤ B*w → |partialU D (partialV D f) p| ≤ B*w/u →
      |partialU D (partialU D (partialV D f)) p| ≤ B/u^3*X^(3/2:ℝ) →
      |partialU D (partialU D r) p| ≤ B*u →
      |partialU D (partialV D r) p| ≤ B*r p*a →
      |partialU D (partialU D (partialV D r)) p| ≤ B*a →
      let g := fun q => O q/partialV D r q
      let h := fun q => Real.log (g q)
      |g p| ≤ B*a → |partialU D h p| ≤ B/u →
      |partialU D (partialU D h) p| ≤ B/u^2*(1+Real.log X) →
      |partialU D (partialU D (partialU D h)) p| ≤ B/u^3*X →
      |partialU D g p| ≤ C*a/u ∧
      |partialU D (partialU D g) p| ≤ C*a/u^2*(1+Real.log X) ∧
      |partialU D (partialU D (partialU D g)) p| ≤ C*a/u^3*X ∧
      |partialU D (partialU D (partialV D g)) p| ≤ C*a/(u^2*v)*X := by
  obtain ⟨V,hV,HV⟩ := gammaCoefficient_secondU_bound B hB
  let W := B+4*B^2+(12*B^2+16*B^3*M)+V
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV0 : 0 ≤ 4*B^2+(12*B^2+16*B^3*M) := by positivity
  have hWb : B ≤ W := by dsimp [W]; linarith only [hV,hV0]
  have hW0 : 4*B^2 ≤ W := by dsimp [W]; nlinarith only [hB,hV,sq_nonneg B,mul_nonneg (pow_nonneg hB 3) hM.le]
  have hW1 : 12*B^2+16*B^3*M ≤ W := by dsimp [W]; nlinarith only [hB,hV,sq_nonneg B]
  have hW2 : V ≤ W := by dsimp [W]; linarith only [hB,hV0]
  obtain ⟨C,hC,H⟩ := gamma_pureU_weighted W hW
  refine ⟨C,hC,?_⟩
  intro D O r f L hs hP4 p hp u v X a hu hu1 hv hx hxEq ha hr0 hrU hRu
    hGeomR hGeomU hGeomR2 w hw hfV hfUV hfUUV hruu hrUV hrUUV g h hg hl1 hl2 hl3
  have hs2 := LocRi191.gtContU_solution_two hs
  have hPos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hP4 q hq)
  have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hx]
  let S := fun q => r q*(partialV D f q)^2/partialV D r q
  have hbw : 0 ≤ u*(B*w)^2 := mul_nonneg hu.le (sq_nonneg _)
  have hS0 : |S p| ≤ 4*B^2/v := by
    rw [show S p = r p*(partialV D f p)^2/partialV D r p from rfl,
      abs_div,abs_mul,abs_of_nonneg hr0,abs_pow,abs_of_pos (hPos p hp)]
    calc
      _ ≤ (u*(B*w)^2)/partialV D r p := div_le_div_of_nonneg_right
        (mul_le_mul hrU (pow_le_pow_left₀ (abs_nonneg _) hfV 2) (sq_nonneg _) hu.le) (hPos p hp).le
      _ ≤ u*(B*w)^2/(1/4) := div_le_div_of_nonneg_left hbw (by norm_num) (hP4 p hp)
      _ = _ := by rw [mul_pow,show w^2 = 1/(u*v) from halfPowerScale_sq hu hv]; field_simp
  have hS1 := gammaCoefficient_firstU_bound hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
    (hs.2.2.2.2.1.of_le (by norm_num)) hp hB hu hv ha hr0 hrU hRu (hP4 p hp)
    hGeomR2 hfV hfUV hrUV
  have hvS : |partialU D (partialU D S) p| ≤ V/(u^2*v)*X := by
    have hh := HV hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1 hP4 hp
      hu hu1 hx hr0 hrU hGeomR hGeomU
      (hRu.trans hB1) hruu (by rw [hw] at hfV; exact hfV.trans_eq (by ring))
      (by rw [hw] at hfUV; exact hfUV.trans_eq (by ring)) hfUUV hrUV hrUUV
    exact hh.trans_eq (by rw [hxEq]; field_simp)
  have hrR := contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1
  have hG3 : ContDiffOn ℝ 3 g D := hs.2.2.1.div hrR (fun q hq => (hPos q hq).ne')
  have hS2 : ContDiffOn ℝ 2 S D :=
    ((hs.2.2.2.1.of_le (by norm_num)).mul
      ((contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1).pow 2)).div
        (hrR.of_le (by norm_num)) (fun q hq => (hPos q hq).ne')
  have he : EqOn (partialV D g) (fun q => g q*S q) D :=
    fun q hq => gamma_partialV_of_solution hs2 hq (hPos q hq)
  exact H hs.2.1 hG3 hS2 (fun q hq => div_pos (hs.2.2.2.2.2.1 q hq) (hPos q hq))
    he hp hu hv hx ha
    (hg.trans (by gcongr))
    (hl1.trans (by gcongr))
    (hl2.trans (by gcongr))
    (hl3.trans (by gcongr))
    (hS0.trans (by gcongr)) (hS1.trans (by gcongr)) (hvS.trans (by gcongr))

/-- RIE-HU U11 on the background: the four incoming gamma rows
follow from the U10 log-gamma bounds and the commuted outgoing equation. -/
theorem background_gammaIncoming_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ uIn < 0, |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      let g := fun q => O q/partialV D r q
      ∀ p ∈ D,
        let X := |p.1/p.2|
        |partialU D g p| ≤ C*X^(c^2)/|p.1| ∧
        |partialU D (partialU D g) p| ≤ C*X^(c^2)/|p.1|^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D g)) p| ≤ C*X^(c^2)/|p.1|^3*X ∧
        |partialU D (partialU D (partialV D g)) p| ≤ C*X^(c^2)/(|p.1|^2*|p.2|)*X := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  obtain ⟨M,hM,HM⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨_,_,A,hA,UA,hUA,hUA1,HA⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UL,hUL,J,hJ,HL⟩ := background_gammaLogIncoming_registered hn hL hparam
  obtain ⟨UG,hUG,G,hG,HG⟩ := background_gamma_first_registered hn hL hparam
  obtain ⟨UX,hUX,N,hN,HX⟩ := background_scalar_mixed_registered hn hL hparam
  obtain ⟨UZ,hUZ,Z,hZ,HZ⟩ := background_mixedThird_registered hn hL hparam
  let P := bootstrapThreshold L (c^2) K
  have hP : 0 < P := riaBc_threshold_positive hL hc hc1 hK
  let U0 := min UA (min UL (min UG (min UX (min UZ P))))
  let Q := 2*|L/2| * A
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let B := 1+A+M+J+G+N+Z+Q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [hA,hM,hJ,hG,hN,hZ,hQ]
  have hBA : A ≤ B := by dsimp [B]; linarith only [hM,hJ,hG,hN,hZ,hQ]
  have hBM : M ≤ B := by dsimp [B]; linarith only [hA,hJ,hG,hN,hZ,hQ]
  have hBJ : J ≤ B := by dsimp [B]; linarith only [hA,hM,hG,hN,hZ,hQ]
  have hBG : G ≤ B := by dsimp [B]; linarith only [hA,hM,hJ,hN,hZ,hQ]
  have hBN : N ≤ B := by dsimp [B]; linarith only [hA,hM,hJ,hG,hZ,hQ]
  have hBZ : Z ≤ B := by dsimp [B]; linarith only [hA,hM,hJ,hG,hN,hQ]
  have hBQ : Q ≤ B := by dsimp [B]; linarith only [hA,hM,hJ,hG,hN,hZ]
  have hBL : |L/2| * A ≤ B := (show |L/2| * A ≤ Q by dsimp [Q]; nlinarith only [mul_nonneg (abs_nonneg (L/2)) hA.le]).trans hBQ
  obtain ⟨C,hC,H⟩ := gammaIncoming_of_backgroundRows B M hB hM hB1
  refine ⟨U0,⟨lt_min hUA (lt_min hUL.1 (lt_min hUG.1 (lt_min hUX.1 (lt_min hUZ.1 hP)))),
    (min_le_left _ _).trans hUA1⟩,C,hC,?_⟩
  intro uIn huIn hcut O r f hs hd D g p hp X
  have lift {U : ℝ} (h : U0 ≤ U) : |uIn| ≤ U := hcut.trans h
  have hs2 := LocRi191.gtContU_solution_two hs
  obtain ⟨H0,H1,H2,_,_,_⟩ := HA c K uIn hparam huIn (lift (min_le_left _ _)) O r f hs2 hd
  have HL' := HL uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HG' := HG uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HX' := HX uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp
  have HZ' := HZ uIn huIn (lift (by simp [U0,min_le_iff])) O r f hs hd p hp
  have hP1 := riaBc_threshold_p1 hL hc hc1 hK huIn (lift (show U0 ≤ P by simp [U0,min_le_iff]))
  have hcl : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpu := hp.2.1
  have hpv := (hD0 hp).2
  let u := |p.1|
  let v := |p.2|
  let a := X^(c^2)
  have hu : 0 < u := abs_pos.mpr hpu.ne
  have hv : 0 < v := abs_pos.mpr hpv.ne
  have hu1 : u ≤ 1 := by
    have hh := (lift (min_le_left _ _)).trans hUA1
    rw [abs_of_neg huIn] at hh
    rw [show u = -p.1 from abs_of_neg hpu]
    linarith only [hh,hp.1]
  have hxEq : X = u/v := abs_div _ _
  have hx : 1 ≤ X := by
    rw [hxEq,one_le_div hv,show u = -p.1 from abs_of_neg hpu,show v = -p.2 from abs_of_neg hpv]
    exact neg_le_neg hp.2.2.1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hx]
  have hP4 (q : ℝ × ℝ) (hq : q ∈ D) : 1/4 ≤ partialV D r q := (H2.1 q hq).1.1
  have hPos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hP4 q hq)
  have hgeom := (H2.1 p hp).1
  have hr0 := (hd.1 p hp).1
  have hrU : r p ≤ u := by
    rw [show u = -p.1 from abs_of_neg hpu]
    linarith only [hgeom.2.2.2.2.2.1,hpu,hpv]
  have hRu : |partialU D r p| ≤ 1 := by
    rw [abs_of_nonpos (by linarith only [hgeom.2.2.1])]
    exact hgeom.2.2.2.1.trans (by norm_num)
  obtain ⟨hGeomU,_,hGeomR2,hGeomR,_⟩ := HM hp hu1 hr0 hrU
  have hruu : |partialU D (partialU D r) p| ≤ B*u :=
    ((H1 p hp).2.2.2.2.2.2.2.2.2.2.2.2.1).trans (mul_le_mul_of_nonneg_right hBA hu.le)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hO0,_,_⟩ := H0 p hp
  have hO : |O p| ≤ A*a := by
    rw [abs_of_pos (hs.2.2.2.2.2.1 p hp),show a = (u/v)^(c^2) from congrArg (·^(c^2)) hxEq]
    exact hO0
  have hOu : |partialU D O p| ≤ A*a/u := by
    rw [show a = (u/v)^(c^2) from congrArg (·^(c^2)) hxEq]
    exact (H1 p hp).2.2.2.2.2.2.2.2.2.2.1
  have hrUV : |partialU D (partialV D r) p| ≤ B*r p*a := by
    have he : partialU D (partialV D r) p = (L/2)*O p*r p := by
      linarith only [(hs.2.2.2.2.2.2 p hp).2.1]
    rw [he,abs_mul,abs_mul,abs_of_nonneg hr0]
    calc
      _ ≤ |L/2| * (A*a)*r p := by gcongr
      _ = (|L/2| * A)*r p*a := by ring
      _ ≤ _ := by gcongr
  have hrUUV : |partialU D (partialU D (partialV D r)) p| ≤ B*a := by
    rw [(radius_secondU_transport_equation hs hcl hp).1,abs_mul]
    calc
      _ ≤ |L/2| * (|partialU D O p| * r p + |O p| * |partialU D r p|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [abs_mul,abs_of_nonneg hr0] using
          abs_add_le (partialU D O p*r p) (O p*partialU D r p)
      _ ≤ |L/2| * ((A*a/u)*u+(A*a)*1) := by gcongr
      _ = Q*a := by dsimp [Q]; rw [div_mul_cancel₀ _ hu.ne']; ring
      _ ≤ _ := by gcongr
  let w := u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)
  have hw : w = 1/u*X^(1/2:ℝ) := by
    have huPow : (u^(1/2:ℝ))^2 = u := by rw [← Real.rpow_mul_natCast hu.le]; norm_num
    dsimp [w]
    rw [hxEq,Real.div_rpow hu.le hv.le,show -(1:ℝ)/2 = -(1/2) by ring,
      Real.rpow_neg hu.le,Real.rpow_neg hv.le]
    field_simp [hu.ne',(Real.rpow_pos_of_pos hu (1/2:ℝ)).ne',(Real.rpow_pos_of_pos hv (1/2:ℝ)).ne']
    ring_nf
    rw [huPow]
  have hfV : |partialV D f p| ≤ B*w := by
    have hh := (H2.2.1 p hp).2.1
    rw [abs_mul,Real.mul_rpow hu.le hv.le] at hh
    exact hh.trans (by gcongr)
  have hfUV : |partialU D (partialV D f) p| ≤ B*w/u := by
    rw [hw]
    calc
      _ ≤ N/u^2*X^(1/2:ℝ) := HX'
      _ ≤ B/u^2*X^(1/2:ℝ) := by gcongr
      _ = _ := by ring
  exact H hs hP4 hp hu hu1 hv hx hxEq ha hr0 hrU hRu
    (hGeomR.trans hBM) (by rw [mul_comm]; exact hGeomU.trans hBM) hGeomR2
    (hw.trans (by ring)) hfV hfUV (HZ'.trans (by gcongr)) hruu hrUV hrUUV
    (HG'.1.trans (by gcongr)) (HL'.1.trans (by gcongr)) (HL'.2.1.trans (by gcongr))
    (HL'.2.2.1.trans (by gcongr))

end CriticalCollapse.RiEps
