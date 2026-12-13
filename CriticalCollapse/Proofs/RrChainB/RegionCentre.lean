module

public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.RrChainB.CenterOnDomain
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem DoubleNull

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.2): the actual epsilon
region contains one common positive outward tube along its entire closed
centre interval. The source small initial-time cutoff gives the tube;
no local tube or covering assumption is needed. -/
theorem rr63Dc2J_regionTube {c Λ eps uIn a : ℝ}
    (hc : cEps c eps ≠ 0) (ha : a < 0) (hu : uIn ≤ a)
    (hsmall : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) ≤ 1/2) :
    0 < -a/2 ∧ ∀ s ∈ Icc uIn a, ∀ t ∈ Icc 0 (-a/2),
      (s,s+t) ∈ regionIEps uIn a c Λ eps := by
  refine ⟨by linarith,?_⟩
  intro s hs t ht
  have hs0 : s < 0 := hs.2.trans_lt ha
  have hu0 : uIn < 0 := hu.trans_lt ha
  have hK : 0 ≤ curveCoeffEps c Λ eps := by
    unfold curveCoeffEps
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hp := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg s)
      (show |s| ≤ |uIn| by rw [abs_of_neg hs0,abs_of_neg hu0]; linarith [hs.1])
      (show 0 ≤ (cEps c eps)^2+1 by positivity)) hK
  have hbound : curveCoeffEps c Λ eps*|s|^((cEps c eps)^2+1) ≤ 1/2 := hp.trans hsmall
  have hpow : |s|^((cEps c eps)^2+2) = |s|^((cEps c eps)^2+1)*|s| := by
    rw [show (cEps c eps)^2+2 = ((cEps c eps)^2+1)+1 by ring,
      Real.rpow_add (abs_pos.mpr hs0.ne),Real.rpow_one]
  have hm := mul_le_mul_of_nonneg_right hbound (abs_nonneg s)
  rw [abs_of_neg hs0] at hm
  refine ⟨hs.1,hs.2,by linarith [ht.1],?_⟩
  rw [RrChainA.rrP_curveFormula hc,hpow,abs_of_neg hs0]
  nlinarith only [hm,hs.2,ht.2]

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.2; P63 §2.9): the initial
time cutoff for the whole closed centre tube is chosen before epsilon
and the initial cone, using the landed compact coefficient bounds. -/
theorem rr63Dc2J_uniformTube {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∀ c eps uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ 1/16 →
      uIn ∈ Ico (-U) 0 → eps < eps1 uIn →
      cEps c eps ≠ 0 ∧ uIn < uEps eps ∧
      0 < -(uEps eps)/2 ∧ ∀ s ∈ Icc uIn (uEps eps),
        ∀ t ∈ Icc 0 (-(uEps eps)/2),
          (s,s+t) ∈ regionIEps uIn (uEps eps) c Λ eps := by
  obtain ⟨Klo,hKlo,Khi,hKhi,hK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hΛ
  obtain ⟨U,hU,HU⟩ := LocRi191.improveA3_small_rpow Khi (7/4) hKhi.le
    (show (0 : ℝ) < 7/4 by norm_num)
  refine ⟨min U (1/2),lt_min hU (by norm_num),min_le_right _ _,?_⟩
  intro c eps uIn hc he0 he1 hu hecut
  have hp := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc he0.le he1
  have hpar := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hp
  have hce : cEps c eps ≠ 0 := by
    intro hz
    have hh := hpar.1
    simp only [hz] at hh
    norm_num at hh
  have hu1 : -1 < uIn := by
    have hh := min_le_right U (1/2 : ℝ)
    linarith [hu.1]
  have ha := (bn01_between_iff hu.2 hu1 he0).mpr hecut
  have hUabs : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith [hu.1,min_le_left U (1/2 : ℝ)]
  have hsmall : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) ≤ 1/2 := by
    have habs1 : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith [hu.1,min_le_right U (1/2 : ℝ)]
    have hpow := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu.2.ne) habs1
      (show (7/4 : ℝ) ≤ (cEps c eps)^2+1 by linarith [hpar.1])
    exact (mul_le_mul (hK c eps hc he0.le he1).2 hpow
      (Real.rpow_nonneg (abs_nonneg _) _) hKhi.le).trans (HU |uIn| ⟨abs_nonneg _,hUabs⟩)
  exact ⟨hce,ha.1,rr63Dc2J_regionTube hce ha.2 ha.1.le hsmall⟩

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.1–2.2): a closed centre
tube supplies interior accumulation even at the interval endpoints.
This geometry justifies commuting the frozen mixed derivatives there. -/
theorem rr63Dc2J_centreAccumulation {D : Set (ℝ × ℝ)} {a b h : ℝ}
    (hab : a < b) (hh : 0 < h)
    (htube : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 h, (s,s+t) ∈ D)
    {s : ℝ} (hs : s ∈ Icc a b) : (s,s) ∈ closure (interior D) := by
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2-p.1 ∈ Icc 0 h}
  let W : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo a b ∧ p.2-p.1 ∈ Ioo 0 h}
  have hTD : T ⊆ D := by
    intro p hp
    simpa using htube p.1 hp.1 (p.2-p.1) hp.2
  have hcv : Convex ℝ T :=
    ((convex_Icc a b).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      ((convex_Icc 0 h).linear_preimage
        ((LinearMap.snd ℝ ℝ ℝ)-(LinearMap.fst ℝ ℝ ℝ)))
  have ho : IsOpen W := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_snd.sub continuous_fst))
  have hWT : W ⊆ T := fun _ hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
  have hne : (interior T).Nonempty := by
    refine ⟨((a+b)/2,(a+b)/2+h/2),(interior_maximal hWT ho) ?_⟩
    dsimp [W]
    constructor <;> constructor <;> linarith
  apply closure_mono (interior_mono hTD)
  rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure ⟨hs,by simpa using (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl,hh.le⟩)⟩

end CriticalCollapse.RrChainB
