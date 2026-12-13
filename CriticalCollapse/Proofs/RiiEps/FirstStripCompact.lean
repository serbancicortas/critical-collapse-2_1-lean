module

public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.RiiEps.FirstPhysicalChart
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Elem

private theorem compact_moving_strip {uIn uEnd : ℝ} {edge : ℝ → ℝ}
    (hu : uIn < uEnd) (hc : Continuous edge)
    (hm : StrictMonoOn edge (Icc uIn uEnd)) :
    let S : Set (ℝ × ℝ) := {p | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ edge p.1 ≤ p.2 ∧ p.2 ≤ edge uEnd}
    IsCompact S ∧ S ⊆ closure (interior S) := by
  intro S
  let F : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1, edge p.1+p.2*(edge uEnd-edge p.1))
  have hF : Continuous F := continuous_fst.prodMk
    ((hc.comp continuous_fst).add (continuous_snd.mul (continuous_const.sub (hc.comp continuous_fst))))
  let K := Icc uIn uEnd ×ˢ Icc (0 : ℝ) 1
  have hm' (u : ℝ) (hu' : u ∈ Icc uIn uEnd) : edge u ≤ edge uEnd :=
    hm.monotoneOn hu' ⟨hu.le,le_rfl⟩ hu'.2
  have himage : F '' K = S := by
    ext p
    constructor
    · rintro ⟨⟨u,t⟩,⟨hu',ht⟩,rfl⟩
      change uIn ≤ u ∧ u ≤ uEnd ∧ edge u ≤ edge u+t*(edge uEnd-edge u) ∧
        edge u+t*(edge uEnd-edge u) ≤ edge uEnd
      have hd := sub_nonneg.mpr (hm' u hu')
      have h0 := mul_nonneg ht.1 hd
      have h1 := mul_le_mul_of_nonneg_right ht.2 hd
      exact ⟨hu'.1,hu'.2,by linarith,by linarith⟩
    · rcases p with ⟨u,V⟩
      intro hp
      have ⟨hu0,hu1,hlo,hhi⟩ := hp
      rcases eq_or_lt_of_le hu1 with rfl | hlt
      · have hV : V = edge u := le_antisymm hhi hlo
        exact ⟨(u,0),⟨⟨hu0,le_rfl⟩,by simp⟩,by simp [F,hV]⟩
      · have hd := sub_pos.mpr (hm ⟨hu0,hu1⟩ ⟨hu.le,le_rfl⟩ hlt)
        let t := (V-edge u)/(edge uEnd-edge u)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hd.le
        have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
        refine ⟨(u,t),⟨⟨hu0,hu1⟩,⟨ht0,ht1⟩⟩,Prod.ext rfl ?_⟩
        change edge u + (V-edge u)/(edge uEnd-edge u) * (edge uEnd-edge u) = V
        rw [div_mul_cancel₀ _ hd.ne']
        ring
  let Ko := Ioo uIn uEnd ×ˢ Ioo (0 : ℝ) 1
  have hcl : closure Ko = K := by
    dsimp [Ko,K]
    rw [closure_prod_eq, closure_Ioo hu.ne, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have hFinside : F '' Ko ⊆ interior S := by
    let O : Set (ℝ × ℝ) :=
      {p | p.1 ∈ Ioo uIn uEnd ∧ edge p.1 < p.2 ∧ p.2 < edge uEnd}
    have hO : IsOpen O :=
      ((isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_lt (hc.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
    apply Subset.trans _ (interior_maximal (t := O) _ hO)
    · rintro _ ⟨⟨u,t⟩,⟨hu',ht⟩,rfl⟩
      have hd := sub_pos.mpr (hm ⟨hu'.1.le,hu'.2.le⟩ ⟨hu.le,le_rfl⟩ hu'.2)
      have h0 := mul_pos ht.1 hd
      have h1 := mul_lt_mul_of_pos_right ht.2 hd
      exact ⟨hu',by change edge u < edge u+t*(edge uEnd-edge u); linarith,
        by change edge u+t*(edge uEnd-edge u) < edge uEnd; linarith⟩
    · exact fun p (hp : p ∈ O) => ⟨hp.1.1.le,hp.1.2.le,hp.2.1.le,hp.2.2.le⟩
  refine ⟨himage ▸ ((isCompact_Icc.prod isCompact_Icc).image hF),?_⟩
  calc
    S = F '' closure Ko := by rw [hcl,himage]
    _ ⊆ closure (F '' Ko) := image_closure_subset_closure_image hF
    _ ⊆ closure (interior S) := closure_mono hFinside

private theorem source_moving_edge (n : ℕ) (hn : 4 ≤ n) {L uIn eps : ℝ}
    (hL : L < 0) (he : 0 < eps) (he1 : eps < 1) :
    let edge := fun u => B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L u)
    Continuous edge ∧
      StrictMonoOn edge (Icc uIn (sourceConeCutoff eps)) ∧
      edge (sourceConeCutoff eps) < 0 := by
  dsimp only
  let c := (1-eps)*Elem.b0c n
  let edge := fun u => B0.b0Vchart n (vCurve c L u)
  have hc : 0 < c := mul_pos (sub_pos.mpr he1) (Elem.b0Par_c_pos n hn)
  have hpow : 1+alphaC c/c^2 = c^2+2 := by
    rw [alphaC,mul_div_cancel_left₀ _ (sq_pos_of_pos hc).ne']
    ring
  have hcurve : Continuous (vCurve c L) := by
    unfold vCurve
    rw [hpow]
    exact (continuous_const.mul
      (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
  have hedge : Continuous edge := by
    have hchart : Continuous (B0.b0Vchart n) := by
      unfold B0.b0Vchart
      exact (continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).neg
    exact hchart.comp hcurve
  have hVneg (u : ℝ) (hu : u < 0) : vCurve c L u < 0 := by
    unfold vCurve
    exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _)) (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))
  have hm : StrictMonoOn edge (Icc uIn (sourceConeCutoff eps)) := by
    intro u hu v hv huv
    have hu' := hu.2.trans_lt (uEps_neg he)
    have hv' := hv.2.trans_lt (uEps_neg he)
    exact (B0.b0Vchart_lt_iff (by omega : 1 ≤ n) (hVneg u hu') (hVneg v hv')).2
      (source_curve_strictMono hc hL hu' hv' huv)
  have hCut : sourceConeCutoff eps < 0 := Elem.uEps_neg he
  exact ⟨hedge,hm,B0.b0Vchart_neg (hVneg _ hCut)⟩

/-- Graph node RIIE1-BD (L.2561, L.2614–2621): the literal first-strip
domain in the integer background chart is compact and every point,
including the terminal corner, belongs to the closure of its interior. -/
theorem first_strip_source_compact (n : ℕ) (hn : 4 ≤ n) {L uIn eps : ℝ}
    (hL : L < 0) (he : 0 < eps) (he1 : eps < 1) (hu : uIn < sourceConeCutoff eps) :
    IsCompact (firstStripSourceDomain n L uIn eps) ∧
      firstStripSourceDomain n L uIn eps ⊆ closure (interior (firstStripSourceDomain n L uIn eps)) := by
  obtain ⟨hc,hm,_⟩ := source_moving_edge (uIn := uIn) n hn hL he he1
  exact compact_moving_strip hu hc hm

/-- Graph node RIIE1-BD (L.2585, L.2614–2621): the paired perturbed
domain is the actual chart image and a compact moving strip. Its
vertical sections are intervals or empty, and the closure of the
interior includes the terminal corner. -/
theorem first_strip_perturbed_compact (n : ℕ) (hn : 4 ≤ n) {L uIn eps : ℝ}
    (hL : L < 0) (he : 0 < eps) (he1 : eps < 1) (hu : uIn < sourceConeCutoff eps) :
    let D := firstStripSourceDomain n L uIn eps
    let DE := (fun p : ℝ × ℝ => (p.1, firstChartCoordinate n eps p.2)) '' D
    IsCompact DE ∧ DE ⊆ closure (interior DE) ∧
      ∀ u : ℝ, ({v : ℝ | (u,v) ∈ DE}).OrdConnected := by
  intro D DE
  let uEnd := sourceConeCutoff eps
  let edge := fun u => B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L u)
  let chart := firstChartCoordinate (n : ℝ) eps
  let edgeE := chart ∘ edge
  obtain ⟨hc,hm,hneg⟩ := source_moving_edge (uIn := uIn) n hn hL he he1
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : 0 < 1+(2*(n : ℝ)-1)*eps*(2-eps) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (by linarith) he.le) (by linarith))
  have hcc : Continuous chart := by
    unfold chart firstChartCoordinate
    exact ((continuous_id.neg).rpow_const (fun _ => Or.inr hexp.le)).neg
  have hcm : StrictMonoOn chart (Iio 0) := by
    intro x hx y hy hxy
    have h := Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) hexp
    exact neg_lt_neg h
  have hEdge (u : ℝ) (hU : u ∈ Icc uIn uEnd) : edge u ≤ edge uEnd :=
    hm.monotoneOn hU ⟨hu.le,le_rfl⟩ hU.2
  have hmaps : MapsTo edge (Icc uIn uEnd) (Iio 0) :=
    fun u hU => (hEdge u hU).trans_lt hneg
  have hE := compact_moving_strip hu (hcc.comp hc) (hcm.comp hm hmaps)
  let S : Set (ℝ × ℝ) :=
    {p | uIn ≤ p.1 ∧ p.1 ≤ uEnd ∧ edgeE p.1 ≤ p.2 ∧ p.2 ≤ edgeE uEnd}
  have heq : DE = S := by
    ext p
    constructor
    · rintro ⟨⟨u,V⟩,hp,rfl⟩
      have hu' : u ∈ Icc uIn uEnd := ⟨hp.1,hp.2.1⟩
      have hv : V < 0 := hp.2.2.2.trans_lt hneg
      exact ⟨hu'.1,hu'.2,hcm.monotoneOn (hmaps hu') hv hp.2.2.1,
        hcm.monotoneOn hv hneg hp.2.2.2⟩
    · rcases p with ⟨u,v⟩
      intro hp
      have hu' : u ∈ Icc uIn uEnd := ⟨hp.1,hp.2.1⟩
      have hmono : MonotoneOn chart (Icc (edge u) (edge uEnd)) :=
        hcm.monotoneOn.mono (fun _ hV => hV.2.trans_lt hneg)
      have hImage := hcc.continuousOn.image_Icc_of_monotoneOn (hEdge u hu') hmono
      have hmem : v ∈ chart '' Icc (edge u) (edge uEnd) := by
        rw [hImage]
        exact hp.2.2
      obtain ⟨V,hV,rfl⟩ := hmem
      exact ⟨(u,V),⟨hu'.1,hu'.2,hV.1,hV.2⟩,rfl⟩
  rw [heq]
  refine ⟨hE.1,hE.2,?_⟩
  intro u
  by_cases hU : u ∈ Icc uIn uEnd
  · have hsection : {v : ℝ | (u,v) ∈ S} = Icc (edgeE u) (edgeE uEnd) := by
      ext v
      simp [S,hU.1,hU.2]
    rw [hsection]
    exact ordConnected_Icc
  · have hsection : {v : ℝ | (u,v) ∈ S} = ∅ := by
      ext v
      simp only [S,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun hp => hU ⟨hp.1,hp.2.1⟩
    rw [hsection]
    exact ordConnected_empty

end CriticalCollapse.RiiEps
