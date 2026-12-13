module

public import CriticalCollapse.Proofs.B0ChainA.CurveSolution
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.GtMisc.Translation
public import CriticalCollapse.Proofs.B0ChainB.Chain
public import CriticalCollapse.Proofs.EpsChainA.DevelopmentExterior
public import CriticalCollapse.Proofs.EpsChainA.DevelopmentInterior
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 B0x287 B0ChainB DoubleNull Elem

/-- BN-03 cone mass computation (TeX L.2351–2357), on the two source
label sets of a single area-gauge development. The Region I integral is
estimated by the canonical centre result. The exterior integral uses
the positive gamma and the background radius and lapse size estimates. -/
theorem bn03_mass_cone_transport
    (n : ℕ) (hn : 4 ≤ n) (Λ K : ℝ) (hΛ : Λ < 0) (hK : 0 ≤ K) :
    ∃ U > 0, ∃ CM > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ a ∈ Ico uIn 0, ∀ ε ∈ Icc (0 : ℝ) 1,
      b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1 → |a| ≤ 1 →
      -1 ≤ b0VC n Λ a →
      ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
        ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
          φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) r (u,b0VGamma n u) /
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
      (∀ p ∈ b0D uIn,
        1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
        (p.2-p.1)/2 ≤ r (toUV n p)) →
      (∀ V ∈ Icc 0 V0, 0 < partialV (b0P n uIn V0) r (a,V)) →
      (∀ V ∈ Icc (b0VC n Λ a) V0, |r (a,V)| ≤ K * |a| ∧ Ω (a,V) ≤ K * |a|^(b0c n^2)) →
      ∀ (D : Set (ℝ × ℝ)) (OE rE φE : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ (r (a,V0)) (fun ρ => (1-ε)*initialScalar n a V0 r φ ρ) D OE rE φE →
      let γ := fun p => Ω p / partialV (b0P n uIn V0) r p
      let γI := fun p => paperLapse n Ω p / partialV (b0D uIn) (fun q => r (toUV n q)) p
      let m := fun v => hawkingMass Λ D OE rE (0,v)
      ∃ eIn eOut : ℝ → ℝ,
        (∀ v ∈ Ico a 0,
          |eIn v| ≤ CM*|a|^(b0c n^2+1) ∧
          m (2*r (a,b0Vchart n v)) =
            ((-2+eIn v)/(γI (a,v)))*(2:ℝ)^(-ε*(2-ε))*(γI (a,v))^(ε*(2-ε))-
              Λ*(r (a,b0Vchart n v))^2+1) ∧
        ∀ V ∈ Icc (b0VC n Λ a) V0,
          |eOut V| ≤ CM*|a|^(b0c n^2+1) ∧
          m (2*r (a,V)) =
            ((-2+eOut V)/(γ (a,V)))*(2:ℝ)^(-ε*(2-ε))*(γ (a,V))^(ε*(2-ε))-
              Λ*(r (a,V))^2+1 := by
  obtain ⟨U,hU,CI,hCI,interior⟩ :=
    EpsChainA.futureNonCollapsingProposition_duREpsilonInterior_development n hn Λ hΛ
  let CE := 4 * (CI + |Λ| * K^2 * 2)
  have hCE : 0 < CE := by dsimp [CE]; positivity
  refine ⟨U,hU,CE,hCE,?_⟩
  intro uIn hu V0 hV0 a ha ε hε hP1 ha1 hVC1 Ω r φ hsol hmono hpositive hsizes D OE rE φE hdev γ γI m
  let DB := b0P n uIn V0
  let F := b0D uIn
  let RI := CriticalCollapse.regionI (b0c n) Λ uIn
  let L := b0VGamma n a
  let vC := b0vC n Λ a
  let VC := b0VC n Λ a
  let OI := paperLapse n Ω
  let rI := fun p => r (toUV n p)
  let φI := fun p => φ (toUV n p)
  let ψ := fun ρ => (1-ε)*initialScalar n a V0 r φ ρ
  have hn1 : 1 ≤ n := by omega
  have hvC : vC < 0 := b0vC_neg n hΛ ha.2
  have hvCa : a < vC := B0ChainA.glue_curve_gap hΛ hu.2 hP1 a ha
  have hVC : VC < 0 := b0Vchart_neg hvC
  have hLVC : L < VC := (b0Vchart_lt_iff hn1 ha.2 hvC).mpr hvCa
  have hLV : L < V0 := (hLVC.trans hVC).trans hV0.1
  have hcone : ∀ t ∈ Icc L V0, (a,t) ∈ DB :=
    fun t ht => ⟨ha.1,ha.2,ht.1,ht.2⟩
  obtain ⟨hpaper,hderV,hmass⟩ := Prio9.bn06_backgroundChart hn hu.2 hV0.1 hsol.1
  have hpaper₂ := GtMisc.gt19_solution_two hpaper
  have hsol₂ := GtMisc.gt19_solution_two hsol.1
  have hCenter : HasCenterData F (phiCenterLog (b0c n)) OI rI φI :=
    Prio9.bn06_backgroundCentreData hpaper₂
      (fun t ht => (hsol.2 t ht).1)
      (fun t ht => (hderV (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hsol.2 t ht).2.2.2)
      (fun t ht => (hmass (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hsol.2 t ht).2.1)
      (fun t ht => (hsol.2 t ht).2.2.1)
      (fun p hp => (hmono p hp).2)
  have hpI (v : ℝ) (hv : v ∈ Ico a 0) : (a,v) ∈ F := ⟨ha.1,hv.1,hv.2⟩
  have hγeq (v : ℝ) (hv : v ∈ Ico a 0) : γI (a,v) = γ (a,b0Vchart n v) := by
    have hJ := (CovRootA.centreChartJacobian hn hv.2).1
    change OI (a,v) / partialV F rI (a,v) = _
    rw [hderV (a,v) (hpI v hv)]
    exact div_div_div_cancel_right₀ hJ.ne' _ _
  have hpos : ∀ V ∈ Icc L V0, 0 < partialV DB r (a,V) := by
    intro V hV
    by_cases hnV : V < 0
    · let v := b0vOfV n V
      have hv : v < 0 := b0vOfV_neg hnV
      have he : b0Vchart n v = V := b0Vchart_b0vOfV hn1 hnV
      have hva : a ≤ v := (b0Vchart_le_iff hn1 ha.2 hv).mp (by rw [he]; exact hV.1)
      have hd := hderV (a,v) (hpI v ⟨hva,hv⟩)
      change partialV F rI (a,v) = partialV DB r (a,b0Vchart n v) /
        (2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1)) at hd
      rw [he] at hd
      have hf : 0 < partialV F rI (a,v) := by linarith [(hmono (a,v) (hpI v ⟨hva,hv⟩)).1]
      rw [hd] at hf
      have hJ := (CovRootA.centreChartJacobian hn hv).1
      change 0 < 2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1) at hJ
      rw [he] at hJ
      exact (div_pos_iff_of_pos_right hJ).mp hf
    · exact hpositive V ⟨le_of_not_gt hnV,hV.2⟩
  have hrad := hsol.1.2.2.2.1.differentiableOn (by norm_num)
  have hD : ∀ V ∈ Icc L V0,
      HasDerivWithinAt (fun s => r (a,s)) (partialV DB r (a,V)) (Icc L V0) V :=
    fun V hV => GammaCe.trace_hasDerivWithinAt hcone (hrad _ (hcone V hV))
  have hcont : ContinuousOn (fun V => r (a,V)) (Icc L V0) :=
    hsol.1.2.2.2.1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hcone
  have hm : StrictMonoOn (fun V => r (a,V)) (Icc L V0) :=
    Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hcont
    (fun V hV => by rw [(hD V hV).derivWithin (uniqueDiffOn_Icc hLV V hV)]; exact hpos V hV)
  have hR0 : r (a,L) = 0 := (hsol.2 a ha).1
  have hRange (V : ℝ) (hV : V ∈ Icc L V0) : r (a,V) ∈ Icc 0 (r (a,V0)) := by
    exact ⟨hR0 ▸ hm.monotoneOn (left_mem_Icc.mpr hLV.le) hV hV.1,
      hm.monotoneOn hV (right_mem_Icc.mpr hLV.le) hV.2⟩
  have hData (V : ℝ) (hV : V ∈ Icc L V0) : ψ (r (a,V)) = (1-ε)*φ (a,V) := by
    have hInv : Function.invFunOn (gaugeF a r) (Icc L V0) (2*r (a,V)) = V :=
      Set.InjOn.leftInvOn_invFunOn (f := gaugeF a r) (fun x hx y hy he =>
        hm.injOn hx hy (by dsimp [gaugeF] at he; linarith)) hV
    simp [ψ,initialScalar,L,hInv]
  have hLabel (v : ℝ) (hv : v ∈ Ico a 0) : b0Vchart n v ∈ Icc L V0 :=
    ⟨(b0Vchart_le_iff hn1 ha.2 hv.2).mpr hv.1,(b0Vchart_neg hv.2).le.trans hV0.1.le⟩
  have hG0 : Ω (a,L)/partialV DB r (a,L) = 2 := by
    have hh := (hCenter.2 (a,a) (hpI a ⟨le_rfl,ha.2⟩) rfl)
    have he := hγeq a ⟨le_rfl,ha.2⟩
    change OI (a,a)/partialV F rI (a,a) = Ω (a,L)/partialV DB r (a,L) at he
    rw [hh.1,hh.2.2.2.2.1] at he
    linarith
  have hIeq := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hIR : RI ⊆ F := by
    intro p hp
    change p ∈ CriticalCollapse.regionI (b0c n) Λ uIn at hp
    rw [← hIeq] at hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
  have hId : UniqueDiffOn ℝ RI := by
    change UniqueDiffOn ℝ (CriticalCollapse.regionI (b0c n) Λ uIn)
    rw [← hIeq]
    exact (B0ChainA.glue_physical_domains hΛ hu.2 hP1).1.unique
  have hsolI := Model2.isDoubleNullSolution_mono hpaper₂ hIR hId
  have hCenterI := RiiOwnerB.centerData_restrict hpaper₂ hId hIR hCenter
  have hCIseg (v : ℝ) (hv : v ∈ Icc a vC) : (a,v) ∈ RI := by
    change (a,v) ∈ CriticalCollapse.regionI (b0c n) Λ uIn
    rw [← hIeq]
    exact ⟨ha.1,ha.2,hv.1,hv.2⟩
  have hDVi (v : ℝ) (hv : v ∈ Icc a vC) : partialV RI rI (a,v) = partialV F rI (a,v) :=
    Model2.partialV_subset hIR hId (hCIseg v hv)
      (hpaper₂.2.2.2.1.differentiableOn (by norm_num) _ (hIR (hCIseg v hv)))
  have hCiPos (v : ℝ) (hv : v ∈ Icc a vC) : 0 < partialV RI rI (a,v) := by
    rw [hDVi v hv]
    linarith [(hmono (a,v) (hIR (hCIseg v hv))).1]
  obtain ⟨_,_,hInterior⟩ := interior (b0c n) (b0Par_c_pos n hn) (b0c_sq_eq n hn) uIn hu
    OI rI φI hsolI hCenterI ε hε a vC hvCa hCIseg hCiPos (r (a,V0)) ψ
    (fun v hv => ⟨hRange _ (hLabel v ⟨hv.1,hv.2.trans_lt hvC⟩),
      hData _ (hLabel v ⟨hv.1,hv.2.trans_lt hvC⟩)⟩) D OE rE φE hdev
  have hInteriorF (v : ℝ) (hv : v ∈ Icc a vC) :
      partialU D rE (0,2*rI (a,v)) = -1/2+
        (∫ t in a..v, Λ/2 * (2:ℝ)^(ε*(2-ε)) * (γI (a,t))^((1-ε)^2) *
          rI (a,t) * partialV F rI (a,t)) ∧
      |partialU D rE (0,2*rI (a,v))+1/2| ≤ CI*|a|^2 := by
    obtain ⟨h1,h2,h3⟩ := hInterior v hv
    have he : (∫ t in a..v, Λ/2 * (2:ℝ)^(ε*(2-ε)) *
        (OI (a,t)/partialV RI rI (a,t))^((1-ε)^2) * rI (a,t) * partialV RI rI (a,t)) =
        (∫ t in a..v, Λ/2 * (2:ℝ)^(ε*(2-ε)) * (γI (a,t))^((1-ε)^2) *
          rI (a,t) * partialV F rI (a,t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc a v := by rwa [uIcc_of_le hv.1] at ht
      dsimp only [γI, OI]
      rw [hDVi t ⟨ht'.1,ht'.2.trans hv.2⟩]
    exact ⟨h1.symm.trans (h2.trans (congrArg (fun x => -1/2+x) he)),h1 ▸ h3⟩
  have hWidth : V0 - VC ≤ 2 := by linarith [hV0.2,hVC1]
  have hq := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  obtain ⟨_,eE,hE⟩ := EpsChainA.futureNonCollapsingProposition_exterior_development_of_backgroundSizes
    ha.2 ha1 hq.2.le hK hε hLVC.le (hVC.trans hV0.1).le hLV hWidth hvCa.le hsol₂ hdev
    hcone hRange hData hpos hG0 hR0 (show r (a,VC) = rI (a,vC) from rfl)
    hInteriorF hsizes
  let eI := fun v => 4*(partialU D rE (0,2*rI (a,v))+1/2)
  refine ⟨fun v => if v ≤ vC then eI v else eE (b0Vchart n v),eE,?_,hE⟩
  intro v hv
  by_cases h : v ≤ vC
  · simp only [ite_eq_left h]
    have hi := (hInteriorF v ⟨hv.1,h⟩).2
    have hpow : |a|^(2:ℕ) ≤ |a|^(b0c n^2+1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.2.ne) ha1 (by exact_mod_cast (show b0c n^2+1 ≤ (2:ℝ) by linarith only [hq.2]))
    have hm := EpsChainA.development_hawkingMass_formula_onCone
      hLV hsol₂ hdev hcone hRange hData hpos hG0 hR0 (b0Vchart n v) (hLabel v hv)
    refine ⟨?_,?_⟩
    · dsimp only [eI,CE]
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (4:ℝ))]
      calc
        _ ≤ 4*(CI * |a|^2) := mul_le_mul_of_nonneg_left hi (by norm_num)
        _ ≤ 4*(CI+|Λ| * K^2 * 2) * |a|^(b0c n^2+1) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul _ hpow (by positivity) (by positivity)
          exact le_add_of_nonneg_right (by positivity)
    · change hawkingMass Λ D OE rE (0,2*r (a,b0Vchart n v)) = _
      rw [hγeq v hv]
      exact hm
  · simp only [ite_eq_right h,hγeq v hv]
    exact hE (b0Vchart n v) ⟨(b0Vchart_le_iff hn1 hvC hv.2).mpr (le_of_not_ge h),
      (b0Vchart_neg hv.2).le.trans hV0.1.le⟩

end CriticalCollapse.BnChainA
