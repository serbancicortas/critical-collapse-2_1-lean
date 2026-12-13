module

public import CriticalCollapse.Proofs.Ria279.B15Pointwise
public import CriticalCollapse.Proofs.Ria279.B15Majorant
public import CriticalCollapse.Proofs.Ria279.B15Log
public import CriticalCollapse.Proofs.GarfEight.Size
public import CriticalCollapse.Proofs.Rij276.NullMajorants

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory Filter Topology DoubleNull GarfExact Ri211 Ria279 Rij276

/-- R63B-4 K4d, RR-63B-STEPS L217: the B15 bulk majorant on the actual
domain follows pointwise from the improved scalar rows and the crude lapse. -/
theorem r63b4_improvedLapseForcing {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {c Λ A B C : ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hd : HasCenterData G (phiCenterLog c) Ω r φ) (hG : G ⊆ D0)
    (hc : |c| ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {p : ℝ × ℝ} (hp : p ∈ G) :
    let f := fun q => φ q-phi c q
    let W := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
    |partialV G f p| ≤ A*(r p)^2*W →
    |partialU G f p| ≤ B*r p*W*|p.2| →
    Ω p ≤ C*(|p.1|/|p.2|)^(c^2) →
    |partialU G (partialV G (logLapseError Ω c)) p| ≤
      ribB15Majorant (c^2) Λ C A B r p := by
  intro f W ha hb hΩ
  have hRef := garfExact_solution c 2 le_rfl
  have hf := hs.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have hg := hRef.2.2.2.2.1.differentiableOn (by norm_num) p (hG hp)
  have eU := Model2.partialU_subset hG hs.2.1 hp hg
  have eV := Model2.partialV_subset hG hs.2.1 hp hg
  have hu := partialU_sub (hs.2.1 p hp) hf (hg.mono hG)
  have hw := rr63aC1_lapseWave (c := c) hs hG hp
  change partialU G f p = _ at hu
  change partialU G (partialV G (logLapseError Ω c)) p =
    -(partialU G φ p*partialV G f p+partialU G f p*partialV G (phi c) p)+
      (Λ/2)*Ω p at hw
  have hQ : partialU G (partialV G (logLapseError Ω c)) p =
      -(partialU G (phi c) p*partialV G f p+
        partialU G f p*partialV G (phi c) p+partialV G f p*partialU G f p)+
        (Λ/2)*Ω p := by
    rw [hw, show partialU G φ p = partialU G f p+partialU G (phi c) p by linarith only [hu]]
    ring
  have hWeights := riaEs_background_weights hc (hG hp)
  have hgv : |partialV G (phi c) p| ≤ (|p.1| * |p.2|)^(-(1:ℝ)/2) := by
    rw [eV,← abs_mul]
    exact hWeights.2.1
  exact ribB15_pointwise (abs_pos.mpr ((hG hp).1.trans_lt (hG hp).2).ne)
    (abs_pos.mpr (hG hp).2.ne) (hd.1 p hp).1 hC hA hB ha hb
    (by simpa only [eU] using hWeights.1) hgv (hs.2.2.2.2.2.1 p hp).le hΩ hQ

/-- R63B-4 K4e, RR-63B-STEPS L218: a signed logarithmic bound after
subtracting the seam primitive gives the unsigned physical lapse bound.
The anomaly carries the background lapse itself and remains separate. -/
theorem r63b4_improvedPhysicalLapse {G : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    {c C E R H A : ℝ} (hG : G ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ G)
    (hΩpos : 0 < Ω p) (hC : 1 ≤ C) (hc : c^2 ≤ 1) (hA : |H| ≤ A)
    (hΩ : Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    (hCorrected : |logLapseError Ω c p-H| ≤
      E*R*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2))) :
    |Ω p-lapse c p| ≤
      C*E*R*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) +
      16*C*lapse c p*A := by
  have hp0 := hG hp
  have hU : 0 < |p.1| := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hV : 0 < |p.2| := abs_pos.mpr hp0.2.ne
  have hRef := garfExact_solution c 2 le_rfl
  have hRefPos := hRef.2.2.2.2.2.1 p hp0
  have hSize := GarfEight.garfEight_lapseSize c hp0
  have hScale : (|p.1|/|p.2|)^(c^2) ≤ 16*lapse c p := by
    have hPow : (4:ℝ)^(-2:ℝ) ≤ (4:ℝ)^(-2*c^2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hc])
    rw [show (4:ℝ)^(-2:ℝ) = 1/16 by norm_num] at hPow
    have hLower := (mul_le_mul_of_nonneg_right hPow
      (Real.rpow_nonneg (show 0 ≤ |p.1|/|p.2| by positivity) (c^2))).trans hSize.2.1
    linarith only [hLower]
  have hM0 : 0 ≤ C*(|p.1|/|p.2|)^(c^2) := by positivity
  have hRefM : lapse c p ≤ C*(|p.1|/|p.2|)^(c^2) := by
    have hX : 0 ≤ (|p.1|/|p.2|)^(c^2) := by positivity
    exact hSize.2.2.1.trans (le_mul_of_one_le_left hX hC)
  have hErr := (abs_add_le (logLapseError Ω c p-H) H).trans (add_le_add hCorrected hA)
  rw [sub_add_cancel] at hErr
  calc
    _ ≤ (C*(|p.1|/|p.2|)^(c^2))*|logLapseError Ω c p| :=
      ribB15_lapse_of_log hΩpos hRefPos hΩ hRefM
    _ ≤ (C*(|p.1|/|p.2|)^(c^2))*
        (E*R*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2))+A) :=
      mul_le_mul_of_nonneg_left hErr hM0
    _ = C*E*R*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) +
        C*(|p.1|/|p.2|)^(c^2)*A := by
      linear_combination C*E*R*ribB15_lapse_weight (d := c^2) hU hV
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hScale (zero_le_one.trans hC)) ((abs_nonneg H).trans hA)
      linarith only [h]

/-- R63B-4 K4d, RR-63B-STEPS L217: the improved lapse forcing over
a possibly clipped incoming segment carries the full B15 radius weight.
The endpoint term is kept so the same estimate can be used with the
centre value or with the prescribed cone anomaly. -/
theorem r63b4_improvedLapseIncomingSegment
    {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {c Λ A B C u v t : ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hd : HasCenterData G (phiCenterLog c) Ω r φ) (hG : G ⊆ D0)
    (hc : |c| ≤ 1) (hdlo : 3/4 ≤ c^2) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hut : u ≤ t) (htv : t ≤ v) (hv : v < 0)
    (hSeg : ∀ s ∈ Icc u t, (s,v) ∈ G)
    (hRadius : ∀ s ∈ Icc u t, r (s,v) ≤ r (u,v))
    (hRU : r (u,v) ≤ |u|) (hgap : v-u ≤ 4*r (u,v))
    (hsmall : (r (u,v))^2*(|u|/|v|)^(c^2) ≤ 1) :
    let f := fun q => φ q-phi c q
    let L := logLapseError Ω c
    (∀ s ∈ Icc u t,
      let W := |s|^(c^2-1/2)*|v|^(-c^2-1/2)
      |partialV G f (s,v)| ≤ A*(r (s,v))^2*W ∧
      |partialU G f (s,v)| ≤ B*r (s,v)*W*|v| ∧
      Ω (s,v) ≤ C*(|s|/|v|)^(c^2)) →
    |partialV G L (u,v)-partialV G L (t,v)| ≤
      ((4/3)*B+4*A+4*A*B+2*|Λ| *C)*r (u,v)*
        (|u|^(c^2+1/2)*|v|^(-c^2-1/2)) := by
  intro f L hRows
  let R := r (u,v)
  let M := fun s => ribB15Majorant (c^2) Λ C A B (fun _ => R) (s,v)
  have hR : 0 ≤ R := (hd.1 (u,v) (hSeg u ⟨le_rfl,hut⟩)).1
  obtain ⟨hMi,hMb⟩ := ribB15_integral (r := fun _ => R) (hut.trans htv) hv hdlo hC hA hB
    continuousOn_const (fun _ _ => ⟨hR,le_rfl⟩) hR hRU hgap hsmall
  have hMclip : IntervalIntegrable M volume u t := hMi.mono_set (by
    rw [uIcc_of_le hut,uIcc_of_le (hut.trans htv)]
    exact fun _ ht => ⟨ht.1,ht.2.trans htv⟩)
  have hMpos (s : ℝ) : 0 ≤ M s := by dsimp [M,ribB15Majorant]; positivity
  have hMbound : (∫ s in u..t, M s) ≤ ∫ s in u..v, M s :=
    intervalIntegral.integral_mono_interval le_rfl hut htv
      (Filter.Eventually.of_forall hMpos) hMi
  have hRef := garfExact_solution c 2 le_rfl
  have hL : ContDiffOn ℝ 2 L G :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      ((hRef.2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne')).mono hG)
  have hPoint (s : ℝ) (ht : s ∈ Ioo u t) :
      |partialU G (partialV G L) (s,v)| ≤ M s := by
    have hI : s ∈ Icc u t := ⟨ht.1.le,ht.2.le⟩
    obtain ⟨ha,hb,hΩ⟩ := hRows s hI
    have hp := hSeg s hI
    have h' := r63b4_improvedLapseForcing hs hd hG hc hA hB hC hp ha hb hΩ
    have hRad : 0 ≤ r (s,v) := (hd.1 _ hp).1
    have hRadLe : r (s,v) ≤ R := hRadius s hI
    refine h'.trans ?_
    dsimp only [M,ribB15Majorant,Prod.fst,Prod.snd]
    gcongr
  have hCont : ContinuousOn (fun s => partialV G L (s,v)) (Icc u t) :=
    (contDiffOn_partialV (n := 1) hL hs.2.1).continuousOn.comp (by fun_prop) hSeg
  have hDeriv (s : ℝ) (ht : s ∈ Ioo u t) :
      HasDerivAt (fun w => partialV G L (w,v)) (partialU G (partialV G L) (s,v)) s := by
    have hPath : HasDerivWithinAt (fun w : ℝ => (w,v)) ((1:ℝ),0) (Icc u t) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    have hDiff := differentiableWithinAt_partialV hL hs.2.1 (hSeg s ⟨ht.1.le,ht.2.le⟩)
    exact (hDiff.hasFDerivWithinAt.comp_hasDerivWithinAt s hPath hSeg).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hFTC := norm_sub_le_integral_of_norm_deriv_le_of_le hut hCont
    (fun s ht => (hDeriv s ht).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun s ht => by rw [(hDeriv s ht).deriv,Real.norm_eq_abs]; exact hPoint s ht) hMclip
  rw [Real.norm_eq_abs,abs_sub_comm] at hFTC
  exact hFTC.trans (hMbound.trans hMb)

end CriticalCollapse.RrChainA
