module

public import CriticalCollapse.Proofs.RiEps.BackgroundMixedThirdRegistered
public import CriticalCollapse.Proofs.RiEps.BackgroundThirdRadiusRegistered
public import CriticalCollapse.Proofs.RiEps.BackgroundTransportRectangles

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter Topology DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- RIE-HU U7 on the background: the third incoming scalar row follows
from the commuted scalar equation on closed background transport rectangles. -/
theorem background_thirdScalar_registered {n : ℕ} {L c K : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (hparam : (c^2,K) ∈ campaignParameters n L) :
    ∃ U0 ∈ Ioc (0:ℝ) 1, ∃ C > 0,
      ∀ uIn < 0, |uIn| ≤ U0 → ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) K uIn) O r f →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D, |partialU D (partialU D (partialU D f)) p| ≤ C/|p.1|^3*|p.1/p.2|^(3/2:ℝ) := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  obtain ⟨M,hM,HM⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨_,_,A,hA,UA,hUA,hUA1,HA⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨US,hUS,S,hS,HS⟩ := background_secondU_registered hn hL hparam
  obtain ⟨UX,hUX,X0,hX0,HX⟩ := background_scalar_mixed_registered hn hL hparam
  obtain ⟨UT,hUT,T,hT,HT⟩ := background_mixedThird_registered hn hL hparam
  obtain ⟨UR,hUR,R,hR,HR⟩ := background_radius_thirdU_registered hn hL hparam
  let P := bootstrapThreshold L (c^2) K
  have hP : 0 < P := riaBc_threshold_positive hL hc hc1 hK
  let U0 := min UA (min US (min UX (min UT (min UR P))))
  let Q := 2 * |L/2| * A
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let B := 1+A+M+S+X0+T+R+Q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith only [hA,hM,hS,hX0,hT,hR,hQ]
  have hBA : A ≤ B := by dsimp [B]; linarith only [hM,hS,hX0,hT,hR,hQ]
  have hBM : M ≤ B := by dsimp [B]; linarith only [hA,hS,hX0,hT,hR,hQ]
  have hBS : S ≤ B := by dsimp [B]; linarith only [hA,hM,hX0,hT,hR,hQ]
  have hBX : X0 ≤ B := by dsimp [B]; linarith only [hA,hM,hS,hT,hR,hQ]
  have hBT : T ≤ B := by dsimp [B]; linarith only [hA,hM,hS,hX0,hR,hQ]
  have hBR : R ≤ B := by dsimp [B]; linarith only [hA,hM,hS,hX0,hT,hQ]
  have hBQ : Q ≤ B := by dsimp [B]; linarith only [hA,hM,hS,hX0,hT,hR]
  have hBL : |L/2| * A ≤ B := (show |L/2| * A ≤ Q by dsimp [Q]; nlinarith only [mul_nonneg (abs_nonneg (L/2)) hA.le]).trans hBQ
  obtain ⟨C,hC,H⟩ := scalarWave_thirdU_weighted B hB
  refine ⟨U0,⟨lt_min hUA (lt_min hUS.1 (lt_min hUX.1 (lt_min hUT.1 (lt_min hUR.1 hP)))),
    (min_le_left _ _).trans hUA1⟩,C,hC,?_⟩
  intro uIn huIn hcut O r f hs hd D
  have liftU {U : ℝ} (hU : U0 ≤ U) : |uIn| ≤ U := hcut.trans hU
  have hs2 := LocRi191.gtContU_solution_two hs
  obtain ⟨H0,H1,H2,_,_,_⟩ := HA c K uIn hparam huIn (liftU (min_le_left _ _)) O r f hs2 hd
  have HS' := HS uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have HX' := HX uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have HT' := HT uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have HR' := HR uIn huIn (liftU (by simp [U0,min_le_iff])) O r f hs hd
  have hP1 := riaBc_threshold_p1 hL hc hc1 hK huIn (liftU (show U0 ≤ P by simp [U0,min_le_iff]))
  have hcl : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hU1 (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact (liftU (min_le_left _ _)).trans hUA1
    linarith only [hh,hp.1]
  have hOff (p : ℝ × ℝ) (hp : p ∈ D) (hoff : p.1 < p.2) :
      |partialU D (partialU D (partialU D f)) p| ≤ C/|p.1|^3*|p.1/p.2|^(3/2:ℝ) := by
    let u := |p.1|
    let x := |p.1/p.2|
    have hu := abs_pos.mpr hp.2.1.ne
    have hv := (hD0 hp).2
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
      ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
    have hxeq : x = u/|p.2| := abs_div _ _
    have hx : 1 ≤ x := by
      rw [hxeq,one_le_div (abs_pos.mpr hv.ne),show u = -p.1 from abs_of_neg hp.2.1,abs_of_neg hv]
      exact neg_le_neg hoff.le
    have hz := (hd.1 _ (hseg p.1 ⟨le_rfl,hoff.le⟩)).2.mpr rfl
    have h := H hs.2.1 hcl (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1
      (fun q hq => by have hh := (hs.2.2.2.2.2.2 q hq).1; linarith only [hh])
      hoff (show p.1 ∈ Icc p.1 p.2 from ⟨le_rfl,hoff.le⟩) hu (hU1 p hp) hx hseg hz
      (fun t ht _ => background_transport_rectangles (sq_nonneg c) hd hp t ht) (by
        intro t ht
        let q : ℝ × ℝ := (p.1,t)
        have hq := hseg t ht
        let y := |p.1/t|
        let z := y^(c^2)
        have htNeg := ht.2.trans_lt hv
        have htPos := abs_pos.mpr htNeg.ne
        have hyEq : y = u/|t| := abs_div _ _
        have hy : 1 ≤ y := by
          rw [hyEq,one_le_div htPos,show u = -p.1 from abs_of_neg hp.2.1,abs_of_neg htNeg]
          exact neg_le_neg ht.1
        have hyx : y ≤ x := by
          rw [hyEq,hxeq]
          exact div_le_div_of_nonneg_left hu.le (abs_pos.mpr hv.ne)
            (by rw [abs_of_neg htNeg,abs_of_neg hv]; exact neg_le_neg ht.2)
        have hz0 : 0 ≤ z := by dsimp [z]; positivity
        have hy1 := Real.rpow_le_rpow (abs_nonneg _) hyx (by norm_num : 0 ≤ (1/2:ℝ))
        have hy3 := Real.rpow_le_rpow (abs_nonneg _) hyx (by norm_num : 0 ≤ (3/2:ℝ))
        have hgeom := (H2.1 q hq).1
        have hr0 := (hd.1 q hq).1
        have hrU : r q ≤ u := by
          rw [show u = -p.1 from abs_of_neg hp.2.1]
          have hh := hgeom.2.2.2.2.2.1
          dsimp [q] at hh
          linarith only [hh,htNeg,hp.2.1]
        have hr1 : |partialU D r q| ≤ 1 := by
          rw [abs_of_nonpos (by linarith only [hgeom.2.2.1])]
          exact hgeom.2.2.2.1.trans (by norm_num)
        have hsc := HM hq (hU1 q hq) hr0 hrU
        have hOU := (H1 q hq).2.2.2.2.2.2.2.2.2.2.1
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hOH,_,_⟩ := H0 q hq
        have hO : |O q| ≤ A*z := by
          rw [abs_of_pos (hs.2.2.2.2.2.1 q hq)]
          simpa only [z,hyEq,q] using hOH
        have hUO : |partialU D O q| ≤ A*z/u := by simpa only [z,hyEq,q,u] using hOU
        have hrUV : |partialU D (partialV D r) q| ≤ B*(r q*z) := by
          have he : partialU D (partialV D r) q = (L/2)*O q*r q := by
            linarith only [(hs.2.2.2.2.2.2 q hq).2.1]
          rw [he,abs_mul,abs_mul,abs_of_nonneg hr0]
          calc
            _ ≤ |L/2| * (A*z)*r q := by gcongr
            _ = (|L/2| * A)*(r q*z) := by ring
            _ ≤ _ := by gcongr
        have hrUUV : |partialU D (partialU D (partialV D r)) q| ≤ B*z := by
          rw [(radius_secondU_transport_equation hs hcl hq).1,abs_mul]
          calc
            _ ≤ |L/2| * (|partialU D O q| * r q + |O q| * |partialU D r q|) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              simpa only [abs_mul,abs_of_nonneg hr0] using
                abs_add_le (partialU D O q*r q) (O q*partialU D r q)
            _ ≤ |L/2| * ((A*z/u)*u+(A*z)*1) := by gcongr
            _ = Q*z := by dsimp [Q]; rw [div_mul_cancel₀ _ hu.ne']; ring
            _ ≤ _ := by gcongr
        have hruu := (H1 q hq).2.2.2.2.2.2.2.2.2.2.2.2.1
        have hruuu : |partialU D (partialU D (partialU D r)) q| ≤ B*x := by
          have hlog : 1+Real.log y ≤ x := by
            linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hy),hyx]
          exact (HR' q hq).1.trans ((mul_le_mul_of_nonneg_left hlog hR.le).trans
            (mul_le_mul_of_nonneg_right hBR (zero_le_one.trans hx)))
        have hfBounds := H2.2.1 q hq
        have hfV : |partialV D f q| ≤ A/u*y^(1/2:ℝ) := by
          have hw : |q.1*q.2|^(-(1:ℝ)/2) = 1/u*y^(1/2:ℝ) := by
            rw [abs_mul,hyEq,show |q.1| = u from rfl, show |q.2| = |t| from rfl,
              Real.mul_rpow hu.le htPos.le,Real.div_rpow hu.le htPos.le,
              show (-(1:ℝ)/2) = -(1/2:ℝ) by ring, div_eq_mul_inv (u^(1/2:ℝ)),
              ← Real.rpow_neg htPos.le]
            rw [show 1/u*(u^(1/2:ℝ)*|t|^(-(1/2:ℝ))) =
                (u^(-1:ℝ)*u^(1/2:ℝ))*|t|^(-(1/2:ℝ)) by rw [Real.rpow_neg_one]; ring,
              ← Real.rpow_add hu]
            norm_num
          have hh := hfBounds.2.1
          rw [hw] at hh
          exact hh.trans_eq (by ring)
        refine ⟨hgeom.1,hr1.trans hB1,hruu.trans (by gcongr),hruuu,r q*z,z,?_,?_,
          hrUV,hrUUV,hfBounds.1.trans (by gcongr),hfV.trans (by gcongr),
          (HX' q hq).trans (by gcongr),(HS' q hq).1.trans (by gcongr),(HT' q hq).trans (by gcongr)⟩
        · calc
            _ = r q*u*z := by ring
            _ ≤ M := hsc.2.2.2.1
            _ ≤ B := hBM
        · calc
            _ = u^2*z := by ring
            _ ≤ M := hsc.1
            _ ≤ B*x := hBM.trans (le_mul_of_one_le_right hB hx))
    simpa only [Prod.eta] using h
  intro p hp
  let E := {q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}
  have : NeBot (𝓝[E] p) := mem_closure_iff_clusterPt.mp
    (Riasm275.MetricBridge.region_subset_closure_offCentre (sq_nonneg c) hK huIn hP1 hp)
  have hf1 := contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hs.2.1
  have hf2 := contDiffOn_partialU (n := 1) hf1 hs.2.1
  have hf3 := (contDiffOn_partialU (n := 0) hf2 hs.2.1).continuousOn
  have hw : ContinuousAt (fun q : ℝ × ℝ => C/|q.1|^3*|q.1/q.2|^(3/2:ℝ)) p :=
    (continuousAt_const.div (continuousAt_fst.abs.pow 3) (pow_ne_zero _ (abs_ne_zero.mpr hp.2.1.ne))).mul
      ((continuousAt_fst.div continuousAt_snd (hD0 hp).2.ne).abs.rpow_const (Or.inr (by norm_num)))
  have hleft := (hf3.abs p hp).mono (show E ⊆ D from fun _ hq => hq.1)
  apply le_of_tendsto_of_tendsto hleft hw.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact hOff q hq.1 hq.2

end CriticalCollapse.RiEps
