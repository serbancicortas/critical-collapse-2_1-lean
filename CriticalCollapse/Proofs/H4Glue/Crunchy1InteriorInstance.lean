module

public import CriticalCollapse.Proofs.H4Glue.Crunchy1Table
public import CriticalCollapse.Proofs.H4Glue.Crunchy1Native
public import CriticalCollapse.Proofs.H4Glue.RegionIICone
public import CriticalCollapse.Proofs.H4Glue.InitialAtCone

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Upg277 B0x287 B0 Elem

/-- Graph nodes H4-RII and H4-RII#exponent-bookkeeping (H4-CHECK
L165–204; H4MG-CLOSE L15–69): evaluate the physical source table on the
same landed background fields. The initial term comes from the proved
centre-data theorem. No transport, matching or exponent premise is added. -/
theorem h4Rii_source_instance
    {n : ℕ} (hn : 4 ≤ n) {Λ uin u V0 CI C : ℝ}
    (hΛ : Λ < 0) (hu : u ∈ Ico uin 0) (hV0 : 0 < V0)
    (huin1 : |uin| ≤ 1)
    (hsmallF : let hc := (Elem.b0Par_c_sq_mem n hn).2 (Elem.b0Par_c_sq_mem n hn).1;
      -R1fu287.r1fU_UF Λ hΛ (Elem.b0c n) hc.1 hc.2 ≤ u)
    (hP1 : |uin| < Elem.b0K n Λ ^ (-(1/(Elem.b0c n^2+1))))
    (hCI : 0 < CI) (hIC : CI ≤ C) (hC : 2 ≤ C)
    (hsmall : C*|uin|^((2*(n:ℝ)-1)/(2*(n:ℝ))+1) ≤ 1/4)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSOL :
      IsDoubleNullSolution 3 Λ (B0.b0P n uin V0) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (B0.b0D uin) ∧
        ContDiffOn ℝ k (fun p => r (B0.toUV n p)) (B0.b0D uin) ∧
        ContDiffOn ℝ k (fun p => φ (B0.toUV n p)) (B0.b0D uin)) ∧
      ∀ u ∈ Ico uin 0,
        r (u,B0.b0VGamma n u)=0 ∧
        hawkingMass Λ (B0.b0P n uin V0) Ω r (u,B0.b0VGamma n u)=0 ∧
        φ (u,B0.b0VGamma n u) = -Elem.b0c n*Real.log (-u) ∧
        partialV (B0.b0P n uin V0) r (u,B0.b0VGamma n u)/
          (2*(n:ℝ)*|B0.b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    (hmono : ∀ q ∈ B0.b0D uin,
      partialV (B0.b0D uin) (fun p => r (B0.toUV n p)) q = 1/2+|Λ|/2*
        (∫ t in q.1..q.2, B0x287.paperLapse n Ω (t,q.2)*r (B0.toUV n (t,q.2))) ∧
      1/2 ≤ partialV (B0.b0D uin) (fun p => r (B0.toUV n p)) q ∧
      (q.2-q.1)/2 ≤ r (B0.toUV n q))
    (hTable :
 (      let D := toUV n '' B0.regionII n Λ uin
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let _dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω p / dV r p
      let logQ := fun p => Real.log (Ω p)
(∀ p ∈ D,
        -- `C0 estimates II`
        CI⁻¹ * |p.1| ≤ r p ∧ r p ≤ CI * |p.1| ∧
        CI⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ CI * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        CI⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        CI⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ CI * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ CI * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ CI * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φ) p| ≤ CI * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ CI * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ CI * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ CI * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          CI * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ CI * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ CI * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV r)) p| ≤ CI * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ CI * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ CI * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3)))))
    (hpre : ∀ p ∈ B0.toUV n '' B0.regionII n Λ uin,
      |r p+p.1/2| ≤ CI*|p.1|^(Elem.b0c n^2+2) ∧
      |partialU (B0.toUV n '' B0.regionII n Λ uin) r p+1/2| ≤ CI*|p.1|^2) :
    ((∃ E : ℝ, 0 < E ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..uCurve (Elem.b0c n) Λ (-|V|^(2*n)), |((partialV (B0.toUV n '' B0.regionII n Λ uin))^[3]
        (fun p => partialV (B0.toUV n '' B0.regionII n Λ uin) r p*partialU (B0.toUV n '' B0.regionII n Λ uin) φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        E*((((h4RiiMonomials n).map
          (fun m => if 0 < m.1+1 then |u|^(m.1+1) else 1)).sum)+|V|^(h4RiiBeta n))) ∧
    (∀ N : ℝ, 4 ≤ N → ∀ m ∈ h4RiiMonomials N,
      m.1+1 ≠ 0 ∧ (m ≠ (-(3/2),N-3,0) → 0 ≤ h4RiiIntegratedExponent N m)) ∧
    (∀ N : ℝ, 4 ≤ N →
      (-(3/2),N-3,0) ∈ h4RiiMonomials N ∧
      h4RiiIntegratedExponent N (-(3/2),N-3,0) = (4*N^2-19*N+3)/(6*N-1)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..uCurve (Elem.b0c n) Λ (-|V|^(2*n)), |((partialV (B0.toUV n '' B0.regionII n Λ uin))^[3]
        (fun p => partialV (B0.toUV n '' B0.regionII n Λ uin) r p*partialU (B0.toUV n '' B0.regionII n Λ uin) φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        B*(1+|V|^(min (0:ℝ) (h4RiiBeta n))))) ∧
    (∃ C_u : ℝ, 0 < C_u ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      |iteratedDerivWithin 4 (fun W => φ (u,W)) (Icc (B0.b0VC n Λ u) 0) V| ≤
        C_u*(1+|V|^(min (0:ℝ) ((4*(n:ℝ)^2-19*(n:ℝ)+3)/(6*(n:ℝ)-1))))) ∧
    (n=4 → ∃ C_u : ℝ, 0 < C_u ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      |iteratedDerivWithin 4 (fun W => φ (u,W)) (Icc (B0.b0VC n Λ u) 0) V| ≤
        C_u*(1+|V|^(-(9/23:ℝ)))) ∧
    (5 ≤ n → ∃ C_u : ℝ, 0 < C_u ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      |iteratedDerivWithin 4 (fun W => φ (u,W)) (Icc (B0.b0VC n Λ u) 0) V| ≤ C_u) := by
  let Ωuv := paperLapse n Ω
  let ruv := fun p => r (B0.toUV n p)
  let φuv := fun p => φ (B0.toUV n p)
  have huin := hu.1.trans_lt hu.2
  obtain ⟨hsoluv,hchart,hcentreSource,hsmooth⟩ := h4Background_native_chart hn huin hV0 hSOL
  have hsol := hSOL.1
  have hrows := h4Rii_source_table hn hCI hIC hTable hpre
  let hc := (Elem.b0Par_c_sq_mem n hn).2 (Elem.b0Par_c_sq_mem n hn).1
  let UF := R1fu287.r1fU_UF Λ hΛ (Elem.b0c n) hc.1 hc.2
  have hUF : 0 < UF := (R1fu287.r1fU Λ hΛ (Elem.b0c n) hc.1 hc.2).2.2.2.2.1
  change -UF ≤ u at hsmallF
  let D := B0.toUV n '' B0.regionII n Λ uin
  let curve := fun V => uCurve (Elem.b0c n) Λ (-|V|^(2*n))
  have hP := (Elem.b0Par_P1 n hn hΛ huin).2 hP1
  have hDsub : D ⊆ B0.toUV n '' B0.b0D uin := by
    rw [B0.toUV_image_b0D (by omega : 1 ≤ n)]
    intro p hp
    have hg := (B0.reg41_region_iff (by omega : 1 ≤ n) hΛ).1 hp
    have hC : B0.b0VGamma n p.1 ≤ B0.b0VC n Λ p.1 :=
      (B0.b0Vchart_le_iff (by omega) hg.2.1 (B0.b0vC_neg n hΛ hg.2.1)).2 (hP p.1 ⟨hg.1,hg.2.1⟩).le
    exact ⟨hg.1,hg.2.1,hC.trans hg.2.2.1,hg.2.2.2⟩
  have hDP : D ⊆ B0.b0P n uin V0 := by
    intro p hp
    have h := (B0.toUV_image_b0D (by omega : 1 ≤ n) uin).subset (hDsub hp)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.le.trans hV0.le⟩
  have hsolD := Model2.isDoubleNullSolution_mono hsol hDP (s1Region_domain hn hΛ).unique
  have hallD := RiiOwnerC.solution_all_orders
    (Trans.isDoubleNullSolution_of_le hsolD (by norm_num : 2 ≤ 2) (by norm_num))
    ⟨hsmooth.1.mono hDsub,hsmooth.2.1.mono hDsub,hsmooth.2.2.mono hDsub⟩
  have hg := h4Rii_source_geometry hn hΛ hu
  obtain ⟨c0,hc0,hpower⟩ := h4Rii_curve_exact_power n hn Λ hΛ
  have hbook := h4Rii_bookkeeping_source_estimates hn hΛ hu huin1 hP1 hC hc0 hsmall
    rfl (fun _ => rfl) hg.1
    (fun V hV => (hg.2 V hV).1)
    (fun V hV => (hg.2 V hV).2.1)
    (fun V hV => (hg.2 V hV).2.2)
    (fun V _ => (hpower V).ge) (hallD 4 (by norm_num)) hrows
  refine ⟨hbook,?_⟩
  let a := B0.b0VC n Λ u
  have ha : a < 0 := B0.b0Vchart_neg (B0.b0vC_neg n hΛ hu.2)
  have hP := (Elem.b0Par_P1 n hn hΛ (hu.1.trans_lt hu.2)).2 hP1 u hu
  have hcentre : B0.b0VGamma n u ≤ a :=
    (B0.b0Vchart_le_iff (by omega) hu.2 (B0.b0vC_neg n hΛ hu.2)).2 hP.le
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu.2, abs_of_neg (hu.1.trans_lt hu.2)] at *
    linarith only [huin1,hu.1]
  have ha1 : -1 ≤ a := by
    have hpower : |u|^(1/(2*(n:ℝ))) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) hu1 (by positivity)
    change -|u|^(1/(2*(n:ℝ))) ≤ a at hcentre
    linarith only [hcentre,hpower]
  have hcone : ∀ V ∈ Ico a 0, (u,V) ∈ D := by
    intro V hV
    exact (hg.2 V hV).2.2 u ⟨le_rfl,(hg.2 V hV).1⟩
  have htrace : MapsTo (fun V => (u,V)) (Icc a 0) (B0.b0P n uin V0) := by
    intro V hV
    exact ⟨hu.1,hu.2,hcentre.trans hV.1,hV.2.trans hV0.le⟩
  have hr4 := hsol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hφ3 := hsol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hpositive : ∀ p ∈ D, 0 < r p := by
    intro p hp
    have hgeom := (B0.reg41_region_iff (by omega) hΛ).1 hp
    have hrow := (hrows p hp).2.2.1
    exact (mul_pos (inv_pos.mpr (by linarith : 0 < C))
      (abs_pos.mpr hgeom.2.1.ne)).trans_le hrow
  have hlower : ∀ V ∈ Ico a 0, C⁻¹*|u| ≤ r (u,V) := by
    intro V hV
    exact (hrows (u,V) (hcone V hV)).2.2.1
  have hclosed : closure (Ico a 0) = Icc a 0 := closure_Ico ha.ne
  have hpositiveClosed : ∀ V ∈ Icc a 0, 0 < r (u,V) := by
    intro V hV
    have hbound : C⁻¹*|u| ≤ r (u,V) :=
      le_on_closure hlower continuousOn_const
        (by simpa only [hclosed,Function.comp_def,id_eq] using hr4.continuousOn)
        (by simpa only [hclosed] using hV)
    exact (mul_pos (inv_pos.mpr (by linarith : 0 < C)) (abs_pos.mpr hu.2.ne)).trans_le hbound
  obtain ⟨E,hE,hIntegral⟩ := hbook.1
  have hdatauv := h4Rii_background_centerData hn (hu.1.trans_lt hu.2) hV0
    hsol (hsoluv 3 (by omega)) hchart hcentreSource hmono
  obtain ⟨A,hA,HA⟩ := h4Rii_initial_at_cone n hn Λ hΛ
  obtain ⟨hNative,hInit⟩ := HA uin u hu.1 ⟨hsmallF,hu.2⟩
    Ω r φ Ωuv ruv φuv hsoluv hdatauv hchart hallD hpositive
  let K := ((h4RiiMonomials n).map (fun m => if 0 < m.1+1 then |u|^(m.1+1) else 1)).sum
  have hK : 0 ≤ K := List.sum_nonneg (fun x hx => by
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> positivity)
  have hinitial : ∀ V ∈ Ico a 0,
      |((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (curve V,V)| ≤
        A*|V|^((n:ℝ)-4) := by
    intro V hV
    exact hInit V hV.2 ⟨(hg.2 V hV).1,(hg.2 V hV).2.1⟩
  obtain ⟨Cu,hCu,hbound⟩ := h4Rii_of_inputs hn ha1 ha hsmallF hUF hA.le hE.le hK
    (hallD 5 (by norm_num)) hg.1 hpositive hcone
    (fun V hV => (hg.2 V hV).1) (fun V hV => (hg.2 V hV).2.2)
    hr4 hφ3 hpositiveClosed hinitial hIntegral
  refine ⟨⟨Cu,hCu,hbound⟩,?_,?_⟩
  · intro hn4
    refine ⟨Cu,hCu,?_⟩
    simpa only [a,hn4,Nat.cast_ofNat,h4Rii_beta_four,
      min_eq_right (by norm_num : -(9/23:ℝ) ≤ 0)] using hbound
  · intro hn5
    refine ⟨2*Cu,by positivity,?_⟩
    intro V hV
    have h := hbound V hV
    rw [min_eq_left (h4Rii_beta_pos (by exact_mod_cast hn5)).le,Real.rpow_zero] at h
    linarith only [h]

end CriticalCollapse.H4Glue
