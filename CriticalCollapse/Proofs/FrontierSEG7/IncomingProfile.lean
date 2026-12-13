module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingAssembly
import CriticalCollapse.Proofs.CondBND_THMp.RadiusJets
import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
import CriticalCollapse.Proofs.Fwd284.Glue
import CriticalCollapse.Proofs.MiscBGB.PhysicalSource
import CriticalCollapse.Proofs.RrChainC.BackgroundCenterFromSolution

@[expose] public section

namespace CriticalCollapse.FrontierSEG7

open Set B0 B0x287 BdFam Cond DoubleNull Elem Eps290 GammaCe Gcc258 Geom Gt36 LocRi191
  NCData Rrx294 RrChainA RrChainC RrChainD Prio12
open scoped ContDiff
set_option autoImplicit false

/-- Proposition 6.5, Step 6 (L.2760–2764). The exterior estimates bound the
three radial scalar jets uniformly over the outgoing width. -/
private theorem exteriorProfileJets {a b : ℝ} (hab : a < b)
    {f r φ : ℝ → ℝ} {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {M s : ℝ} (hM : 0 ≤ M) (hs : 0 < s)
    (hf : ContDiffOn ℝ 3 f (Icc a b)) (hr : ContDiffOn ℝ 3 r I)
    (hmap : MapsTo r I (Icc a b)) (hφ : EqOn (f ∘ r) φ I)
    (hSlope : ∀ v ∈ I, s ≤ derivWithin r I v)
    (hData : ∀ v ∈ I,
      |φ v| ≤ M ∧ |derivWithin φ I v| ≤ M ∧
      |iteratedDerivWithin 2 φ I v| ≤ M ∧ |iteratedDerivWithin 3 φ I v| ≤ M ∧
      |iteratedDerivWithin 2 r I v| ≤ M ∧ |iteratedDerivWithin 3 r I v| ≤ M) :
    let B := M + M/s + M/s^2 + M^2/s^3 + M/s^3 + 4*M^2/s^4 + 3*M^3/s^5
    ∀ v ∈ I, ∀ i : ℕ, i ≤ 3 → |iteratedDerivWithin i f (Icc a b) (r v)| ≤ B := by
  intro B v hv i hi
  obtain ⟨hφ0,hφ1,hφ2,hφ3,hr2,hr3⟩ := hData v hv
  have hd := hs.trans_le (hSlope v hv)
  have pow_le {k : ℕ} : s^k ≤ derivWithin r I v ^ k :=
    pow_le_pow_left₀ hs.le (hSlope v hv) _
  have scale {x y : ℝ} (k : ℕ) (hx : |x| ≤ y) :
      |x / derivWithin r I v ^ k| ≤ y / s ^ k := by
    rw [abs_div,abs_of_pos (pow_pos hd _)]
    exact (div_le_div_of_nonneg_right hx (pow_nonneg hd.le _)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg x).trans hx) (pow_pos hs _) pow_le)
  have hProduct {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) : |x*y| ≤ M^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) hM
  obtain ⟨g1,g2,g3⟩ := BondiConv2.bondiRadialConversions
    (fun p => f p.2) (fun p => r p.2) 0 v I (Icc a b) hI (uniqueDiffOn_Icc hab)
    hv hmap hf hr hd.ne'
  change derivWithin f (Icc a b) (r v) = _ at g1
  change iteratedDerivWithin 2 f (Icc a b) (r v) = _ at g2
  change iteratedDerivWithin 3 f (Icc a b) (r v) = _ at g3
  have hφ1eq : derivWithin (fun w => f (r w)) I v = derivWithin φ I v :=
    derivWithin_congr hφ (hφ hv)
  have hφ2eq : iteratedDerivWithin 2 (fun w => f (r w)) I v = iteratedDerivWithin 2 φ I v :=
    iteratedDerivWithin_congr hφ hv
  have hφ3eq : iteratedDerivWithin 3 (fun w => f (r w)) I v = iteratedDerivWithin 3 φ I v :=
    iteratedDerivWithin_congr hφ hv
  rw [hφ1eq] at g1 g2 g3
  rw [hφ2eq] at g2 g3
  rw [hφ3eq] at g3
  have h1 := scale 1 hφ1
  simp only [pow_one] at h1
  have h2 := scale 2 hφ2
  have h3 := scale 3 hφ3
  have h21 := scale 3 (hProduct hr2 hφ1)
  have h31 := scale 4 (hProduct hr3 hφ1)
  have h32 := scale 4 (x := 3 * iteratedDerivWithin 2 r I v * iteratedDerivWithin 2 φ I v)
    (y := 3*M^2) (by rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
                     exact mul_le_mul_of_nonneg_left (hProduct hr2 hφ2) (by norm_num))
  have h33 := scale 5 (x := 3 * iteratedDerivWithin 2 r I v ^ 2 * derivWithin φ I v)
    (y := 3*M^3) (by
      rw [mul_assoc,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (3:ℝ)),abs_mul,abs_pow]
      have hSq := pow_le_pow_left₀ (abs_nonneg _) hr2 2
      exact mul_le_mul_of_nonneg_left ((mul_le_mul hSq hφ1 (abs_nonneg _) (by positivity)).trans_eq (by ring))
        (by norm_num))
  interval_cases i
  · rw [iteratedDerivWithin_zero]
    change |(f ∘ r) v| ≤ B
    rw [hφ hv]
    exact hφ0.trans (by
      dsimp [B]
      linarith only [show 0 ≤ M/s by positivity,show 0 ≤ M/s^2 by positivity,
        show 0 ≤ M^2/s^3 by positivity,show 0 ≤ M/s^3 by positivity,
        show 0 ≤ 4*M^2/s^4 by positivity,show 0 ≤ 3*M^3/s^5 by positivity])
  · rw [iteratedDerivWithin_one,g1]
    exact h1.trans (by dsimp [B]; linarith only [hM,show 0 ≤ M/s^2 by positivity,
      show 0 ≤ M^2/s^3 by positivity,show 0 ≤ M/s^3 by positivity,
      show 0 ≤ 4*M^2/s^4 by positivity,show 0 ≤ 3*M^3/s^5 by positivity])
  · rw [g2]
    exact (abs_sub _ _).trans ((add_le_add h2 h21).trans (by
      dsimp [B]
      linarith only [hM,show 0 ≤ M/s by positivity,show 0 ≤ M/s^3 by positivity,
        show 0 ≤ 4*M^2/s^4 by positivity,show 0 ≤ 3*M^3/s^5 by positivity]))
  · rw [g3]
    calc
      _ ≤ (M/s^3 + 3*M^2/s^4 + M^2/s^4) + 3*M^3/s^5 :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h3 h32)) h31)) h33)
      _ ≤ B := by
        dsimp [B]
        rw [show 4*M^2/s^4 = 3*M^2/s^4+M^2/s^4 by ring]
        linarith only [hM,show 0 ≤ M/s by positivity,show 0 ≤ M/s^2 by positivity,
          show 0 ≤ M^2/s^3 by positivity]

/-- Proposition 6.5, Step 6 (L.2760–2764). The scalar profile has a
width-independent incoming-jet bound. The negative half-cone is fixed
by the prescribed centre data, and the positive half uses the exterior rows. -/
theorem regionIIEpsilonPart2Proposition_uniformIncomingProfile (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ u ∈ Ico (-U) 0, ∃ B > 0, ∀ V₀ > 0, ∀ Ω r φ,
      let c := b0c n
      let DB := b0P n u V₀
      let L := b0VGamma n u
      let f := RiiEps.backgroundConeData n u V₀ r φ
      let J := Icc 0 (r (u,V₀))
      IsSection3to5Background n c Λ u V₀ A (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) Ω r φ →
      IsDoubleNullSolution 3 Λ DB Ω r φ →
      HasCenterData (b0D u) (phiCenterLog c) (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
      (∀ p ∈ DB, 0 < partialV DB r p) →
      r (u,L) = 0 →
      (∀ p ∈ regionExt u V₀, kappaLN n c Λ/4*|p.1|^(c^2+2) ≤ partialV (regionExt u V₀) r p) →
      0 < r (u,V₀) ∧ ContDiffOn ℝ 3 f J ∧
      (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ B) ∧
      ∀ V ∈ Icc L V₀, ∀ i : ℕ, i ≤ 2 →
        iteratedDerivWithin i f J (r (u,V)) = (BdBondi.radial DB r)^[i] φ (u,V) := by
  obtain ⟨UC,VC,_,_,_,hUC,hVC,_,_,_,refBackground⟩ := B0ChainC.b0Bg_source n hn Λ hΛ
  let U := min (1/2) (min UC (MiscBGB.bgSourceCutoff hn hΛ))
  refine ⟨U,lt_min (by norm_num) (lt_min hUC (MiscBGB.bgSourceCutoff_pos hn hΛ)),?_⟩
  intro u hu
  have hNear {Z : ℝ} (hZ : U ≤ Z) : u ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg hZ).trans hu.1,hu.2⟩
  have hAbs : |u| ≤ 1 := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1, show U ≤ 1/2 from min_le_left _ _]
  have hAbsUC : |u| ≤ UC := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp (hNear ((min_le_right _ _).trans (min_le_left _ _))).1
  obtain ⟨O₀,r₀,φ₀,hSource,hMonoPaper,hExt₀,hPos₀,hData₀,_⟩ :=
    refBackground u VC hAbsUC hu.2 hVC le_rfl
  have hSol₀ := hSource.1
  have hCenter₀ := RrChainC.rr64bW_centerDataFromB0Sol hn hΛ hu.2 hVC hSource
  have hLower₀ := (hPos₀.2 (u,0) ⟨le_rfl,hu.2,le_rfl,hVC.le⟩).2.2.trans_le
    (hPos₀.2 (u,0) ⟨le_rfl,hu.2,le_rfl,hVC.le⟩).2.1
  have hEnd₀ := hLower₀.trans_le (hPos₀.2 (u,VC) ⟨le_rfl,hu.2,hVC.le,le_rfl⟩).1
  let J₀ := Icc 0 (r₀ (u,VC))
  let f₀ := RiiEps.backgroundConeData n u VC r₀ φ₀
  have hReg₀ : ContDiffOn ℝ 3 f₀ J₀ := by
    have hEq : B0ChainB.initialScalar n u VC r₀ φ₀ = f₀ := rfl
    simpa only [hEq, B0x287.gaugeF,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      (hData₀ VC ⟨hVC,le_rfl⟩).2.2.1
  obtain ⟨B₀,hB₀,hBneg⟩ := RiiEps.background_jet_bound hEnd₀ hReg₀
  let c := b0c n
  let s := kappaLN n c Λ/4*|u|^(c^2+2)
  let M := A*(1+|Real.log (-u)|)
  let BX := M + M/s + M/s^2 + M^2/s^3 + M/s^3 + 4*M^2/s^4 + 3*M^3/s^5
  have hM : 0 ≤ M := mul_nonneg hA.le (by positivity)
  have hs : 0 < s := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛ0 : 0 < |Λ| := abs_pos.mpr hΛ.ne
    have hu0 : 0 < |u| := abs_pos.mpr hu.2.ne
    dsimp [s, kappaLN]
    positivity
  refine ⟨max B₀ BX,hB₀.trans_le (le_max_left _ _),?_⟩
  intro V₀ hV₀ Ω r φ c' DB L f J hBg hSol hCenter hPos hZero hExt
  have hn₁ : 1 ≤ n := by omega
  have hL0 : L < 0 := b0Vchart_neg hu.2
  have hLV := hL0.trans hV₀
  have ray (V : ℝ) (hV : V ∈ Icc L V₀) : (u,V) ∈ DB := ⟨le_rfl,hu.2,hV⟩
  obtain ⟨hInj,hInv⟩ := regionIIEpsilonPart2_fullBackgroundInverse hn₁ hSol hPos
  obtain ⟨hMono,hImage,hReg,_,hIdent⟩ := regionIIEpsilonPart2_bondiProfile hLV hSol hPos ray hInj hInv
  rw [hZero] at hImage hReg hIdent
  let F := fun ρ => φ (Function.invFunOn (bondiMap r) DB (u,ρ))
  have hProfile : EqOn f F J := by
    intro ρ hρ
    obtain ⟨V,hV,rfl⟩ := (hImage.symm ▸ hρ : ρ ∈ (fun V => r (u,V)) '' Icc L V₀)
    exact (RiiEps.backgroundConeData_at_radius hMono hV).trans (hIdent V hV).1.symm
  have hf : ContDiffOn ℝ 3 f J := hReg.congr hProfile
  have hr0 : 0 < r (u,0) := by
    have h := hMono ⟨le_rfl,hLV.le⟩ ⟨hL0.le,hV₀.le⟩ hL0
    exact hZero ▸ h
  have hRight : r (u,0) < r (u,V₀) :=
    hMono ⟨hL0.le,hV₀.le⟩ ⟨hLV.le,le_rfl⟩ hV₀
  have hEnd := hr0.trans hRight
  have sourceA := Prio12.rr64A_standingBackgroundNegative hn hΛ
    (hNear ((min_le_right _ _).trans (min_le_right _ _))) hV₀ hSol hCenter
  have sourceB := Prio12.rr64A_standingBackgroundNegative hn hΛ
    (hNear ((min_le_right _ _).trans (min_le_right _ _))) hVC hSol₀ hCenter₀
  have hNegI : Icc L 0 ⊆ Icc L V₀ := Icc_subset_Icc le_rfl hV₀.le
  have hNegI₀ : Icc L 0 ⊆ Icc L VC := Icc_subset_Icc le_rfl hVC.le
  have eqNeg (g g₀ : ℝ × ℝ → ℝ) (h : ∀ p ∈ b0D u, g (toUV n p) = g₀ (toUV n p))
      (hg : ContinuousOn g DB) (hg₀ : ContinuousOn g₀ (b0P n u VC)) :
      EqOn (fun V => g (u,V)) (fun V => g₀ (u,V)) (Icc L 0) := by
    apply EqOn.of_subset_closure (s := Ico L 0)
      (fun V hV => ?_)
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun V hV => ray V (hNegI hV)))
      (hg₀.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun V hV => ⟨le_rfl,hu.2,hNegI₀ hV⟩))
      Ico_subset_Icc_self
    · rw [closure_Ico hL0.ne]
    · have hp : (u,V) ∈ toUV n '' b0D u := by
        rw [toUV_image_b0D hn₁]
        exact ⟨le_rfl,hu.2,hV.1,hV.2⟩
      obtain ⟨p,hp,hpV⟩ := hp
      exact (congrArg g hpV).symm.trans ((h p hp).trans (congrArg g₀ hpV))
  have hrEq := eqNeg r r₀ (fun p hp => (sourceA p hp).2.1.trans (sourceB p hp).2.1.symm)
    hSol.2.2.2.1.continuousOn hSol₀.2.2.2.1.continuousOn
  have hφEq := eqNeg φ φ₀ (fun p hp => (sourceA p hp).2.2.trans (sourceB p hp).2.2.symm)
    hSol.2.2.2.2.1.continuousOn hSol₀.2.2.2.2.1.continuousOn
  have extSub (z : ℝ) (hz : 0 < z) : regionExt u z ⊆ b0P n u z :=
    fun _ p => ⟨p.1,p.2.1,(b0Vchart_neg p.2.1).le.trans p.2.2.1,p.2.2.2⟩
  have hPosV₀ (p : ℝ × ℝ) (hp : p ∈ regionExt u VC) :
      0 < partialV (b0P n u VC) r₀ p := by
    rw [← Model2.partialV_subset (extSub VC hVC) (CovRootA.uniqueDiffOn_regionExt hVC) hp
      (hSol₀.2.2.2.1.differentiableOn (by norm_num) _ (extSub VC hVC hp))]
    exact (hExt₀ p hp).2.trans_le (hExt₀ p hp).1
  have hMono₀ := RiiEps.background_radius_strictMono hn₁ hu.2 hVC hSol₀
    (hSource.2.1 3).2.1 (fun p hp => (hMonoPaper p hp).2.1) hPosV₀
  let Jneg := Icc 0 (r (u,0))
  have hJneg : Jneg ⊆ J := Icc_subset_Icc le_rfl hRight.le
  have hJneg₀ : Jneg ⊆ J₀ := Icc_subset_Icc le_rfl
    ((hrEq ⟨hL0.le,le_rfl⟩).trans_le (hPos₀.2 (u,VC) ⟨le_rfl,hu.2,hVC.le,le_rfl⟩).1)
  have hNegImage : (fun V => r (u,V)) '' Icc L 0 = Jneg := by
    have hC : ContinuousOn (fun V => r (u,V)) (Icc L 0) :=
      hSol.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun V hV => ray V (hNegI hV))
    rw [hC.image_Icc_of_monotoneOn hL0.le (hMono.monotoneOn.mono hNegI), hZero]
  have hFNeg : EqOn f f₀ Jneg := by
    intro ρ hρ
    obtain ⟨V,hV,rfl⟩ := (hNegImage.symm ▸ hρ : ρ ∈ (fun V => r (u,V)) '' Icc L 0)
    calc
      _ = φ (u,V) := RiiEps.backgroundConeData_at_radius hMono (hNegI hV)
      _ = φ₀ (u,V) := hφEq hV
      _ = f₀ (r (u,V)) := by rw [show r (u,V) = r₀ (u,V) from hrEq hV]; exact (RiiEps.backgroundConeData_at_radius hMono₀ (hNegI₀ hV)).symm
  have negBound (i : ℕ) (hi : i ≤ 3) (ρ : ℝ) (hρ : ρ ∈ Jneg) :
      |iteratedDerivWithin i f J ρ| ≤ B₀ := by
    have hi' : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
    rw [← Fwd284.h4Area_iteratedDerivWithin_subset hJneg (uniqueDiffOn_Icc hr0)
      (uniqueDiffOn_Icc hEnd) hf hi' hρ, iteratedDerivWithin_congr hFNeg hρ,
      Fwd284.h4Area_iteratedDerivWithin_subset hJneg₀ (uniqueDiffOn_Icc hr0)
        (uniqueDiffOn_Icc hEnd₀) hReg₀ hi' hρ]
    exact hBneg i hi ρ (hJneg₀ hρ)
  let DE := regionIIV n c Λ u ∪ regionExt u V₀
  let IE := Icc (0 : ℝ) V₀
  have hpExt (z : ℝ) (hz : z ∈ IE) : (u,z) ∈ regionExt u V₀ := ⟨le_rfl,hu.2,hz⟩
  have hpDE (z : ℝ) (hz : z ∈ IE) : (u,z) ∈ DE := Or.inr (hpExt z hz)
  have hSolE : IsDoubleNullSolution 3 Λ DE Ω r φ := hBg.2.2.2.1
  have hRE := hSolE.2.2.2.1
  have hFE := hSolE.2.2.2.2.1
  have hν (z : ℝ) (hz : z ∈ IE) : derivWithin (fun v => r (u,v)) IE z = partialV DE r (u,z) :=
    (GammaCe.trace_hasDerivWithinAt hpDE (hRE.differentiableOn (by norm_num) _ (hpDE z hz))).derivWithin
      (uniqueDiffOn_Icc hV₀ z hz)
  have hExtSlope (z : ℝ) (hz : z ∈ IE) : s ≤ derivWithin (fun v => r (u,v)) IE z := by
    rw [hν z hz, ← Model2.partialV_subset
      (subset_union_right : regionExt u V₀ ⊆ DE) (CovRootA.uniqueDiffOn_regionExt hV₀) (hpExt z hz)
      (hRE.differentiableOn (by norm_num) _ (hpDE z hz))]
    exact hExt _ (hpExt z hz)
  have hmapE : MapsTo (fun v => r (u,v)) IE J :=
    fun z hz => by
      change r (u,z) ∈ Icc 0 (r (u,V₀))
      rw [← hImage]
      exact mem_image_of_mem _ ⟨hL0.le.trans hz.1,hz.2⟩
  have hTraceE : EqOn (f ∘ fun v => r (u,v)) (fun v => φ (u,v)) IE :=
    fun z hz => RiiEps.backgroundConeData_at_radius hMono ⟨hL0.le.trans hz.1,hz.2⟩
  have hMge : A ≤ M := le_mul_of_one_le_right hA.le (by linarith only [abs_nonneg (Real.log (-u))])
  have grow {x e : ℝ} (h : x ≤ A*|u|^e) (he : 0 ≤ e) : x ≤ M :=
    (h.trans (mul_le_of_le_one_right hA.le (Real.rpow_le_one (abs_nonneg _) hAbs he))).trans hMge
  have hDataE z (hz : z ∈ IE) :
      |φ (u,z)| ≤ M ∧ |derivWithin (fun v => φ (u,v)) IE z| ≤ M ∧
      |iteratedDerivWithin 2 (fun v => φ (u,v)) IE z| ≤ M ∧
      |iteratedDerivWithin 3 (fun v => φ (u,v)) IE z| ≤ M ∧
      |iteratedDerivWithin 2 (fun v => r (u,v)) IE z| ≤ M ∧
      |iteratedDerivWithin 3 (fun v => r (u,v)) IE z| ≤ M := by
    have rows := hBg.2.2.2.2.2.2.2 (u,z) (hpExt z hz)
    have hΦ1 := Cond.bndThmp_outgoing_trace_jet hV₀ hSolE.2.1 hpDE 1 (hFE.of_le (by norm_num)) hz
    have hΦ2 := Cond.bndThmp_outgoing_trace_jet hV₀ hSolE.2.1 hpDE 2 (hFE.of_le (by norm_num)) hz
    have hΦ3 := Cond.bndThmp_outgoing_trace_jet hV₀ hSolE.2.1 hpDE 3 hFE hz
    have hR2 := Cond.bndThmp_outgoing_trace_jet hV₀ hSolE.2.1 hpDE 2 (hRE.of_le (by norm_num)) hz
    have hR3 := Cond.bndThmp_outgoing_trace_jet hV₀ hSolE.2.1 hpDE 3 (hRE.of_le (by norm_num)) hz
    rw [iteratedDerivWithin_one] at hΦ1
    rw [hΦ1,hΦ2,hΦ3,hR2,hR3]
    exact ⟨rows.2.1.trans (by dsimp [M]; nlinarith only [hA]),
      grow rows.2.2.2.2.1 (by positivity), grow rows.2.2.2.2.2.1 (by positivity),
      grow rows.2.2.2.2.2.2.1 (by positivity),
      grow rows.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by positivity),
      grow rows.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by positivity)⟩
  have posBound := exteriorProfileJets hEnd (uniqueDiffOn_Icc hV₀) hM hs hf
    ((hRE.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).comp
      (contDiffOn_const.prodMk contDiffOn_id) hpDE) hmapE hTraceE hExtSlope hDataE
  refine ⟨hEnd,hf,?_,?_⟩
  · intro i hi ρ hρ
    rcases le_or_gt ρ (r (u,0)) with hρ₀ | hρ₀
    · exact (negBound i hi ρ ⟨hρ.1,hρ₀⟩).trans (le_max_left _ _)
    obtain ⟨z,hz,rfl⟩ := (hImage.symm ▸ hρ : ρ ∈ (fun V => r (u,V)) '' Icc L V₀)
    have hz₀ : 0 ≤ z := by
      by_contra! h
      exact hρ₀.not_ge (hMono.monotoneOn hz ⟨hL0.le,hV₀.le⟩ h.le)
    exact (posBound z ⟨hz₀,hz.2⟩ i hi).trans (le_max_right _ _)
  · intro V hV i hi
    have hρ : r (u,V) ∈ J := by
      change r (u,V) ∈ Icc 0 (r (u,V₀))
      rw [← hImage]
      exact mem_image_of_mem _ hV
    obtain ⟨p0,p1,p2⟩ := hIdent V hV
    rw [iteratedDerivWithin_congr hProfile hρ]
    interval_cases i
    · exact p0
    · exact p1
    · exact p2

end CriticalCollapse.FrontierSEG7
