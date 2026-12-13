module

public import CriticalCollapse.Proofs.FrontierBNC.NearCentreBounds
public import CriticalCollapse.Proofs.BnChainC.Steps13
public import CriticalCollapse.Proofs.BnChainC.SecondInterpolation

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set B0 B0x287 Elem BnChainA Geom CentreExt Bnc181 BnChainB BnChainC GGGou2 GtCt14 Gcc258

/-- BNC-08#steps-1-3 on the common chart. The near-centre scalar
bound is derived on the prescribed solution before integrating the
log-lapse transport from the centre. -/
theorem bnc08Steps13
    {n : ℕ} (hn : 4 ≤ n) {Λ a V0 ea eb vStar ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (ha : a < 0) (ha1 : |a| < 1) (hV0 : 0 < V0) (hab : ea ≤ eb)
    (hJ : Icc ea eb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hStar : vStar ∈ Ioo (uEps ea) 0)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBG :
      IsDoubleNullSolution 3 Λ (b0P n a V0) Ωb rb φb ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ωb) (b0D a) ∧
        ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0, rb (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V0) Ωb rb (u,b0VGamma n u) = 0 ∧
        φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V0) rb (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    {X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ} :
    let J := Icc ea eb
    let H := bnc01CommonCoordinate n vStar
    let D := fun ε => bnc04Domain a (uEps ε) (X ε)
    let ω := fun ε p => Real.log (Ω ε p)
    (∀ ε ∈ J, vStar ≤ X ε ∧ X ε ≤ H V0) →
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ ε ∈ J, ∀ u ∈ Icc a (uEps ε), r ε (u,u) = 0 ∧ Ω ε (u,u) = 1 ∧
      partialV (D ε) (r ε) (u,u) = 1/2 ∧ φ ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) →
    (∀ ε ∈ J, ∀ v ∈ Icc (uEps ε) vStar,
      r ε (uEps ε,v) = rb (toUV n (uEps ε,v)) ∧
      φ ε (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
    (∃ m > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p) →
    (∃ C > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      |Ω ε p| ≤ C ∧ |r ε p| ≤ C ∧
      ∀ f ∈ [Ω ε,r ε,φ ε,ω ε],
        |partialU (D ε) f p| ≤ C ∧ |partialV (D ε) f p| ≤ C) →
    ∃ δ > 0, ∃ B > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
      |((partialU (D ε))^[2] (r ε)) p| ≤ B ∧
      |((partialU (D ε))^[3] (r ε)) p| ≤ B ∧
      (δ < p.2-p.1 → |((partialU (D ε))^[2] (φ ε)) p| ≤ B) ∧
      |((partialU (D ε))^[2] (ω ε)) p| ≤ B := by
  intro J H D ω hTop hs hCen hTrace hRad hFirst
  obtain ⟨m,hm,hRad⟩ := hRad
  obtain ⟨C,hC,hFirst⟩ := hFirst
  have hea : 0 < ea := (hJ ⟨le_rfl,hab⟩).1
  have hMax (ε : ℝ) (he : ε ∈ J) : uEps ε ≤ uEps ea :=
    bn01_strictAntiOn.antitoneOn hea (hJ he).1 he.1
  have hLeft (ε : ℝ) (he : ε ∈ J) : a < uEps ε := by
    have hcap := (hJ he).2
    unfold bncFamilyCutoff at hcap
    exact ((bn01_between_iff ha (lt_of_lt_of_le (neg_lt_neg ha1) (neg_abs_le a))
      (hJ he).1).mpr (hcap.trans_le (by simp [min_le_iff]))).1
  have hRight (ε : ℝ) (he : ε ∈ J) : uEps ε < X ε :=
    ((hMax ε he).trans_lt hStar.1).trans_le (hTop ε he).1
  have hPositive (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) (hp' : p.1 < p.2) :
      0 < r ε p := (mul_pos hm (sub_pos.mpr hp')).trans_le (hRad ε he p hp).2
  obtain ⟨d,hd,A,hA,hNear⟩ :=
    retainedNearCentreBounds hn hΛ ha ha1 hV0 hab hJ hStar (hBG := hBG)
      (E := J) Subset.rfl (fun ε he => (hTop ε he).1) hs hPositive hCen hTrace
  let δ := min d (vStar-uEps ea) / 2
  have hδ : 0 < δ := half_pos (lt_min hd (sub_pos.mpr hStar.1))
  have h2δ : 2*δ ≤ d := by
    dsimp [δ]
    linarith only [min_le_left d (vStar-uEps ea)]
  have hWidth (ε : ℝ) (he : ε ∈ J) : uEps ε+δ ≤ X ε := by
    have hw := min_le_right d (vStar-uEps ea)
    dsimp only [δ] at hδ ⊢
    linarith only [hδ,hw,hMax ε he,(hTop ε he).1]
  let L := max 0 (H V0-a)
  let Z := max (2*C/δ+A*δ) (C^2/(m*δ))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  let K := max C (max Z (|Λ|/2*C^2))
  have hCK : C ≤ K := le_max_left _ _
  have hZK : Z ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hNorm (ε : ℝ) (he : ε ∈ J) : Model2.IsCenterNormalized (centreTriangle a (uEps ε)) (r ε) := by
    have hSub : centreTriangle a (uEps ε) ⊆ D ε := fun p hp =>
      ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans (hRight ε he).le⟩
    constructor
    · ext p
      constructor
      · rintro ⟨hp,hzero⟩
        refine ⟨hp,?_⟩
        change p.1 = p.2
        by_contra hne
        exact (hPositive ε he p (hSub hp) (lt_of_le_of_ne hp.2.1 hne)).ne' hzero
      · rintro ⟨hp,hdiag⟩
        rcases p with ⟨u,v⟩
        change u = v at hdiag
        subst v
        exact ⟨hp,(hCen ε he u ⟨hp.1,hp.2.2⟩).1⟩
    · intro t ht
      rw [Model2.partialV_subset hSub (uniqueDiffOn_centreTriangle (hLeft ε he)) ht
        ((hs ε he).2.2.2.1.differentiableOn (by norm_num) _ (hSub ht))]
      exact (hCen ε he t ⟨ht.1,(hSub ht).2.1⟩).2.2.1
  have hMixed (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |partialU (D ε) (partialV (D ε) (φ ε)) p| ≤ Z := by
    by_cases h : p.2-p.1 ≤ δ
    · by_cases hEdge : p.2+δ ≤ X ε
      · have hmap : MapsTo (fun t : ℝ => (p.1,t)) (Icc p.2 (p.2+δ)) (D ε) :=
          fun t ht => ⟨hp.1,hp.2.1,hp.2.2.1.trans ht.1,ht.2.trans hEdge⟩
        have hEst := bn05f_mixed_intermediate_jet (D := D ε) (f := φ ε)
          (hs ε he).2.1 hδ hA (hs ε he).2.2.2.2.1 hmap
          (fun t ht => ((hFirst ε he _ (hmap ht)).2.2 _ (by simp)).1)
          (fun t ht => by
            have hW := (hNear ε he _ (hmap ht) (by linarith only [h2δ,h,ht.2])).2
              [false,false,true] rfl
            exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hW)
        have hComm := Calc.partialV_partialU_comm (hs ε he).2.1
          (Cext206.bn17_mem_closure_interior (hLeft ε he) (hRight ε he))
          ((hs ε he).2.2.2.2.1.of_le (by norm_num)) hp
        rw [← hComm]
        exact hEst.trans (le_max_left _ _)
      · exfalso
        have hNow := hWidth ε he
        have ht := hp.2.1
        have hn : p.1+2*δ ≤ X ε := by
          have hh := min_le_right d (vStar-uEps ea)
          dsimp only [δ]
          linarith only [hh,ht,hMax ε he,(hTop ε he).1]
        exact hEdge (by linarith only [h,hn])
    · have hGap : δ < p.2-p.1 := lt_of_not_ge h
      have hLocal := (mul_le_mul_of_nonneg_left hGap.le hm.le).trans (hRad ε he p hp).2
      have hr : 0 < r ε p := (mul_pos hm hδ).trans_le hLocal
      have hEq := ((hs ε he).2.2.2.2.2.2 p hp).1
      have hF := (hFirst ε he p hp).2.2
      have hAr := hF (r ε) (by simp)
      have hAp := hF (φ ε) (by simp)
      have hEst :
          |-(partialU (D ε) (r ε) p*partialV (D ε) (φ ε) p)-
            partialV (D ε) (r ε) p*partialU (D ε) (φ ε) p| ≤ 2*C^2 := by
        calc
          _ ≤ |partialU (D ε) (r ε) p| *|partialV (D ε) (φ ε) p|+
              |partialV (D ε) (r ε) p| *|partialU (D ε) (φ ε) p| := by
                simpa only [abs_neg,abs_mul] using abs_sub
                  (-(partialU (D ε) (r ε) p*partialV (D ε) (φ ε) p))
                  (partialV (D ε) (r ε) p*partialU (D ε) (φ ε) p)
          _ ≤ 2*C^2 := by
            have h₁ := mul_le_mul hAr.1 hAp.2 (abs_nonneg _) hC.le
            have h₂ := mul_le_mul hAr.2 hAp.1 (abs_nonneg _) hC.le
            nlinarith only [h₁,h₂]
      rw [← hEq,abs_mul,abs_of_pos (by positivity : 0 < 2*r ε p)] at hEst
      apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ (mul_pos hm hδ)).2
      have hh := mul_le_mul_of_nonneg_right hLocal (abs_nonneg
        (partialU (D ε) (partialV (D ε) (φ ε)) p))
      nlinarith only [hh,hEst]
  have hRows (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |r ε p| ≤ K ∧ |partialU (D ε) (r ε) p| ≤ K ∧ |partialV (D ε) (r ε) p| ≤ K ∧
      |partialU (D ε) (φ ε) p| ≤ K ∧ |partialV (D ε) (φ ε) p| ≤ K ∧
      |partialU (D ε) (ω ε) p| ≤ K ∧ |partialU (D ε) (partialV (D ε) (φ ε)) p| ≤ K ∧
      |partialU (D ε) (partialV (D ε) (r ε)) p| ≤ K ∧ |partialU (D ε) (Ω ε) p| ≤ K := by
    obtain ⟨hO,hr,hF⟩ := hFirst ε he p hp
    have hr' := hF (r ε) (by simp)
    have hp' := hF (φ ε) (by simp)
    have hw := hF (ω ε) (by simp)
    have hDu := (hF (Ω ε) (by simp)).1
    have hRu : |partialU (D ε) (partialV (D ε) (r ε)) p| ≤ |Λ|/2*C^2 := by
      rw [show partialU (D ε) (partialV (D ε) (r ε)) p = Λ/2*Ω ε p*r ε p from
        by linarith only [((hs ε he).2.2.2.2.2.2 p hp).2.1]]
      rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ |Λ|/2*C*C := by gcongr
        _ = _ := by ring
    exact ⟨hr.trans hCK,hr'.1.trans hCK,hr'.2.trans hCK,hp'.1.trans hCK,hp'.2.trans hCK,
      hw.1.trans hCK,(hMixed ε he p hp).trans hZK,
      hRu.trans ((le_max_right _ _).trans (le_max_right _ _)),hDu.trans hCK⟩
  obtain ⟨B,hB,hBound⟩ := bnc08_steps13_on_polygon hδ hm (hC.le.trans hCK) hA
    (le_max_left _ _) hLeft hRight
    (fun ε he => (sub_le_sub_right (hTop ε he).2 a).trans (le_max_right _ _))
    hs hNorm (fun ε he t ht => (hCen ε he t ht).2.1)
    (fun ε he p hp => (hRad ε he p hp).2) hRows
    (fun ε he p hp h => (hNear ε he p hp (h.trans (by linarith only [hδ,h2δ]))).1)
  exact ⟨δ,hδ,B,hB,fun ε he p hp =>
    let h := hBound ε he p hp
    ⟨h.1,h.2.1,fun _ => h.2.2.1,h.2.2.2⟩⟩

end CriticalCollapse.FrontierBNC
