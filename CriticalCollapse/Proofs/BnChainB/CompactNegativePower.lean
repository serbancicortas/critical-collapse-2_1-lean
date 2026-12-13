module

public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull

private theorem negative_power_jets {M T : Set ℝ}
    (hM : IsCompact M) (hT : IsCompact T) (hNeg : T ⊆ Iio (0 : ℝ)) :
    ∃ C ≥ 1, ∀ m ∈ M, ∀ a b : ℝ, a < b → Icc a b ⊆ T →
      ContDiffOn ℝ 4 (fun v : ℝ => -(-v)^m) (Icc a b) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ v ∈ Icc a b,
        |iteratedDerivWithin j (fun w : ℝ => -(-w)^m) (Icc a b) v| ≤ C := by
  let D := (univ : Set ℝ) ×ˢ Iio (0 : ℝ)
  let F := fun p : ℝ × ℝ => -(-p.2)^p.1
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_Iio (0 : ℝ))
  have hSub : M ×ˢ T ⊆ D := fun _ hp => ⟨mem_univ _,hNeg hp.2⟩
  have hLog : ContDiffOn ℝ 4 (fun p : ℝ × ℝ => Real.log (-p.2)) D :=
    (show ContDiffOn ℝ 4 (fun p : ℝ × ℝ => -p.2) D by fun_prop).log
      (fun p hp => (neg_pos.mpr hp.2).ne')
  have hF : ContDiffOn ℝ 4 F D := by
    apply (hLog.mul contDiffOn_fst).exp.neg.congr
    intro p hp
    exact congrArg Neg.neg (Real.rpow_def_of_pos (neg_pos.mpr hp.2) _)
  have hOne (j : Fin 5) : ∃ C > 0, ∀ p ∈ M ×ˢ T, |((partialV D)^[j.val] F) p| ≤ C := by
    have hc := (Calc.contDiffOn_iterate_partialV hD j.val 0
      (hF.of_le (by exact_mod_cast (show 0+j.val ≤ 4 by omega)))).continuousOn
    obtain ⟨B,hB⟩ := (hM.prod hT).exists_bound_of_continuousOn (hc.mono hSub)
    refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    intro p hp
    exact (show |((partialV D)^[j.val] F) p| ≤ B by
      simpa only [Real.norm_eq_abs] using hB p hp).trans (le_max_right _ _)
  choose C hC hBounds using hOne
  refine ⟨max 1 (∑ j, C j),le_max_left _ _,?_⟩
  intro m hm a b hab habT
  have hLine : ∀ v ∈ Icc a b, (m,v) ∈ D := fun v hv => hSub ⟨hm,habT hv⟩
  refine ⟨hF.comp (contDiffOn_const.prodMk contDiffOn_id) hLine,?_⟩
  intro j hj v hv
  change |iteratedDerivWithin j (fun w => F (m,w)) (Icc a b) v| ≤ _
  rw [Prio9.bn06_null_line_jets hD (uniqueDiffOn_Icc hab) m hLine j
    (hF.of_le (by exact_mod_cast hj)) v hv]
  let i : Fin 5 := ⟨j,by omega⟩
  exact (hBounds i (m,v) ⟨hm,habT hv⟩).trans
    ((Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ i)).trans (le_max_right _ _))

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5).
The negative outgoing power map and its explicit reciprocal-exponent
inverse have uniform fourth jets and positive lower slopes on the
moving closed intervals. Both the physical and power images stay on
compact subsets of the negative axis. -/
theorem bncdCH_compact_negative_power {M T : Set ℝ}
    (hM : IsCompact M) (hT : IsCompact T)
    (hPos : M ⊆ Ioi (0 : ℝ)) (hNeg : T ⊆ Iio (0 : ℝ)) :
    ∃ K ≥ 1, ∀ m ∈ M, ∀ a b : ℝ, a < b → Icc a b ⊆ T →
      let f := fun v : ℝ => -(-v)^m
      let fi := fun V : ℝ => -(-V)^m⁻¹
      let I := Icc a b
      let J := Icc (f a) (f b)
      IsIncrDiffeoOn 4 f fi I J ∧
      (∀ j : ℕ, j ≤ 4 →
        (∀ v ∈ I, |iteratedDerivWithin j f I v| ≤ K) ∧
        (∀ V ∈ J, |iteratedDerivWithin j fi J V| ≤ K)) ∧
      (∀ v ∈ I, K⁻¹ ≤ derivWithin f I v) ∧
      (∀ V ∈ J, K⁻¹ ≤ derivWithin fi J V) := by
  let powNeg := fun p : ℝ × ℝ => -(-p.2)^p.1
  have hp (p : ℝ × ℝ) (h : p.2 < 0) : powNeg p < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr h) _)
  let T' := powNeg '' (M ×ˢ T)
  have hT' : IsCompact T' := by
    apply (hM.prod hT).image_of_continuousOn
    exact ((continuousOn_snd.neg.rpow continuousOn_fst
      (fun p hp => Or.inl (neg_pos.mpr (hNeg hp.2)).ne')).neg)
  have hT'Neg : T' ⊆ Iio (0 : ℝ) := by
    rintro _ ⟨p,hpM,rfl⟩
    exact hp p (hNeg hpM.2)
  have hM' : IsCompact ((fun m : ℝ => m⁻¹) '' M) :=
    hM.image_of_continuousOn (continuousOn_id.inv₀ (fun m hm => (hPos hm).ne'))
  obtain ⟨A,hA,hForward⟩ := negative_power_jets hM hT hNeg
  obtain ⟨B,hB,hInverse⟩ := negative_power_jets hM' hT' hT'Neg
  let K := max A B
  have hK : 1 ≤ K := hA.trans (le_max_left _ _)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K,hK,?_⟩
  intro m hm a b hab habT f fi I J
  have hm0 : 0 < m := hPos hm
  have hIneg : I ⊆ Iio 0 := habT.trans hNeg
  have hmono : StrictMonoOn f (Iio (0 : ℝ)) := by
    intro v hv w hw hvw
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_pos.mpr hw).le (neg_lt_neg hvw) hm0)
  have hJ : f a < f b :=
    hmono (hIneg ⟨le_rfl,hab.le⟩) (hIneg ⟨hab.le,le_rfl⟩) hab
  obtain ⟨hf,hfB⟩ := hForward m hm a b hab habT
  have hIm : f '' I = J :=
    hf.continuousOn.image_Icc_of_monotoneOn hab.le (hmono.mono hIneg).monotoneOn
  have hJT : J ⊆ T' := by
    rw [← hIm]
    rintro V ⟨v,hv,rfl⟩
    exact ⟨(m,v),⟨hm,habT hv⟩,rfl⟩
  obtain ⟨hi,hiB⟩ := hInverse m⁻¹ (mem_image_of_mem _ hm) (f a) (f b) hJ hJT
  have hLeft : LeftInvOn fi f I := by
    intro v hv
    change -(-(-(-v)^m))^m⁻¹ = v
    rw [neg_neg,← Real.rpow_mul (neg_pos.mpr (hIneg hv)).le,
      mul_inv_cancel₀ hm0.ne', Real.rpow_one, neg_neg]
  have hMap : MapsTo f I J := fun v hv => hIm ▸ mem_image_of_mem f hv
  have hRight : RightInvOn fi f J := by
    intro V hV
    obtain ⟨v,hv,rfl⟩ := (hIm.symm ▸ hV : V ∈ f '' I)
    rw [hLeft hv]
  have hInvMap : MapsTo fi J I := by
    intro V hV
    obtain ⟨v,hv,rfl⟩ := (hIm.symm ▸ hV : V ∈ f '' I)
    simpa only [hLeft hv] using hv
  have hd : IsIncrDiffeoOn 4 f fi I J :=
    ⟨ordConnected_Icc,ordConnected_Icc,⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩,
      hMap,hInvMap,hLeft,hRight,hf,hi,hmono.mono hIneg⟩
  have hF j hj v hv : |iteratedDerivWithin j f I v| ≤ K :=
    (hfB j hj v hv).trans (le_max_left _ _)
  have hB' j hj V hV : |iteratedDerivWithin j fi J V| ≤ K :=
    (hiB j hj V hV).trans (le_max_right _ _)
  have h1 : 1 ≤ (4 : ℕ) := by norm_num
  have hLo (v : ℝ) (hv : v ∈ I) : K⁻¹ ≤ derivWithin f I v := by
    have hp := hd.derivWithin_pos h1 hv
    have hb' := hB' 1 (by norm_num) (f v) (hMap hv)
    rw [iteratedDerivWithin_one,hd.derivWithin_inv_eq h1 (hMap hv),hLeft hv,
      abs_of_pos (inv_pos.mpr hp)] at hb'
    simpa only [inv_inv] using (inv_le_inv₀ hK0 (inv_pos.mpr hp)).2 hb'
  have hLi (V : ℝ) (hV : V ∈ J) : K⁻¹ ≤ derivWithin fi J V := by
    have hp := hd.derivWithin_pos h1 (hInvMap hV)
    have hb' := hF 1 (by norm_num) (fi V) (hInvMap hV)
    rw [iteratedDerivWithin_one,abs_of_pos hp] at hb'
    rw [hd.derivWithin_inv_eq h1 hV]
    exact (inv_le_inv₀ hK0 hp).2 hb'
  exact ⟨hd,fun j hj => ⟨hF j hj,hB' j hj⟩,hLo,hLi⟩

end CriticalCollapse.BnChainB
