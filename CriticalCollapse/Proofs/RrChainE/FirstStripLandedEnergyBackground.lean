module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData MiscBGB RiiEps

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.2). The landed IIF-BG bounds,
including the raw matching scalar trace, apply on the actual physical strip.
The background solves the equations there and the partials in its energy
coefficients are taken within that strip, including on its boundary. -/
theorem rr64c1_landedEnergyBackground {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0,
      ∀ uIn eps : ℝ, uIn ∈ Ico (-U) 0 → 0 < eps → eps ≤ E →
      let D := firstStripSourceDomain n Λ uIn eps
      let O := bgCommonLapse hn hΛ uIn
      let r := bgCommonRadius hn hΛ uIn
      let phi := bgCommonScalar hn hΛ uIn
      let v := vCurveEps (b0c n) Λ eps
      let I := regionIEps uIn (uEps eps) (b0c n) Λ eps
      let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      UniqueDiffOn ℝ D → UniqueDiffOn ℝ I →
      IsDoubleNullSolution 3 Λ D O r phi ∧
      (∀ p ∈ D,
        let w := |p.1|
        let y := |p.2|
        |p.1|/3 ≤ r p ∧ r p ≤ w ∧ (r p)⁻¹ ≤ C*w^(-1:ℝ) ∧
        |partialU D r p| ≤ 1 ∧ O p*r p ≤ C*w^(b0c n^2+1) ∧
        partialV D r p ≤ C*(y^(2*(n:ℝ)-1)+w^(b0c n^2+2)) ∧
        |partialV D phi p| ≤ C*(y^((n:ℝ)-1)*w^(-1/2:ℝ)+w^(b0c n^2+1)) ∧
        |partialU D phi p| ≤ C*w^(-1:ℝ)) ∧
      (∀ p ∈ I, |bgSourceRadius hn hΛ uIn p| ≤ |p.1|) ∧
      DifferentiableOn ℝ (bgSourceRadius hn hΛ uIn) (I ∪ T) ∧
      DifferentiableOn ℝ (bgSourceScalar hn hΛ uIn) (I ∪ T) ∧
      (∀ u ∈ Icc uIn (uEps eps),
        |partialV I (bgSourceScalar hn hΛ uIn)
          (u,vCurveEps (b0c n) Λ eps u)| ≤
          C*|vCurveEps (b0c n) Λ eps u|^(-1/2:ℝ)*|u|^(-1/2:ℝ)) := by
  obtain ⟨UB,hUB,_,hUBS,EB,hEB,hEB16,B,hB,HB⟩ := iifBg hn hΛ
  obtain ⟨UG,hUG,_,EG,hEG,_,HG⟩ :=
    bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  obtain ⟨_,_,UR,hUR,_,_,HR⟩ := bgSource_regionI_bounds hn hΛ
  let U := min UB (min UG UR)
  let E := min EB EG
  let C := max 3 B
  have hBC : B ≤ C := le_max_right _ _
  refine ⟨U,lt_min hUB (lt_min hUG hUR),E,lt_min hEB hEG,(min_le_left _ _).trans hEB16,
    C,hB.trans_le hBC,?_⟩
  intro uIn eps hu he heE D O r phi v I T hD hI
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUBS).trans huB.1,huB.2⟩
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have huG : |uIn| ≤ UG :=
    hcut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huR : |uIn| ≤ UR :=
    hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBRows := HB eps uIn he (heE.trans (min_le_left _ _)) huB
  have hG (u : ℝ) (hu : u ∈ Icc uIn (uEps eps)) :=
    HG eps uIn u he (heE.trans (min_le_right _ _)) huG hu
  have hce : cEps (b0c n) eps ≠ 0 := by
    have he16 := heE.trans ((min_le_left EB EG).trans hEB16)
    exact mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hRawI : I ⊆ b0D uIn := by
    intro q hq
    have hqU : q.1 ∈ Icc uIn (uEps eps) := ⟨hq.1,hq.2.1⟩
    exact ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt
      (vCurveEps_neg (b0c n) Λ eps q.1 hΛ hce (hqU.2.trans_lt (uEps_neg he)))⟩
  have hRawT : T ⊆ b0D uIn := by
    intro q hq
    have hCorner := hG (uEps eps) ⟨hq.1.1.trans hq.1.2,le_rfl⟩
    exact ⟨hq.1.1,(hG q.1 hq.1).2.2.1.trans hq.2.1,
      hq.2.2.trans_lt (bgSource_regionI_subset hn hΛ uIn hCorner).2.2⟩
  have hpRaw (p : ℝ × ℝ) :
      p ∈ D → ∃ q : ℝ × ℝ, q.1 ∈ Icc uIn (uEps eps) ∧
        vCurveEps (b0c n) Λ eps q.1 ≤ q.2 ∧
        q.2 ≤ vCurveEps (b0c n) Λ eps (uEps eps) ∧ toUV n q = p := by
    intro hp
    change p ∈ firstStripSourceDomain n Λ uIn eps at hp
    rw [first_strip_source_eq_image (by omega : 1 ≤ n) hΛ] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨q,⟨hq.1.1,hq.1.2.1⟩,hq.1.2.2.1,hq.2,rfl⟩
  let A := toUV n '' b0D uIn
  have hSub : D ⊆ A := by
    intro p hp
    obtain ⟨q,hq,hqLo,hqHi,rfl⟩ := hpRaw p hp
    exact ⟨q,hRawT ⟨hq,hqLo,hqHi⟩,rfl⟩
  have hSol : IsDoubleNullSolution 3 Λ A O r phi :=
    bgSource_common_chart_solution hn hΛ uIn huS 3 (by norm_num)
  refine ⟨Model2.isDoubleNullSolution_mono hSol hSub hD,?_,?_⟩
  · intro p hp w y
    obtain ⟨q,hq,hqLo,hqHi,rfl⟩ := hpRaw p hp
    obtain ⟨hrLo,hrHi,hru,_,hO,hrv,_,hpu,hpv⟩ := hBRows.1 q.1 q.2 hq hqLo hqHi
    have hpA := hSub hp
    have hdr := (hSol.2.2.2.1.differentiableOn (by norm_num)) _ hpA
    have hdphi := (hSol.2.2.2.2.1.differentiableOn (by norm_num)) _ hpA
    have hw : 0 < w := abs_pos.mpr (hq.2.trans_lt (uEps_neg he)).ne
    have hInv : (r (toUV n q))⁻¹ ≤ C*w^(-1:ℝ) := by
      calc
        _ ≤ (w/3)⁻¹ := inv_anti₀ (by positivity) hrLo
        _ = 3*w^(-1:ℝ) := by rw [Real.rpow_neg_one,inv_div,div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hOr : O (toUV n q)*r (toUV n q) ≤ C*w^(b0c n^2+1) := by
      calc
        _ ≤ (B*w^(b0c n^2))*w := mul_le_mul hO hrHi
          ((lt_of_lt_of_le (by positivity : 0 < w/3) hrLo).le) (by positivity)
        _ = B*w^(b0c n^2+1) := by rw [Real.rpow_add hw,mul_assoc,Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hBC (by positivity)
    refine ⟨hrLo,hrHi,hInv,?_,hOr,?_,?_,?_⟩
    · rw [Model2.partialU_subset hSub hD hp hdr]
      exact hru
    · rw [Model2.partialV_subset hSub hD hp hdr]
      rw [add_comm]
      exact hrv.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
    · rw [Model2.partialV_subset hSub hD hp hdphi]
      exact hpv.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
    · rw [Model2.partialU_subset hSub hD hp hdphi]
      exact hpu.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
  · have hRawSol := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
    have hRadius := hRawSol.2.2.2.1.differentiableOn (by norm_num)
    have hScalar := hRawSol.2.2.2.2.1.differentiableOn (by norm_num)
    have hValue : ∀ p ∈ I, |bgSourceRadius hn hΛ uIn p| ≤ |p.1| := by
      intro p hp
      have hEdge := hG p.1 ⟨hp.1,hp.2.1⟩
      have hpK : p ∈ Ri211.regionK (b0c n^2)
          ((4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)) uIn :=
        ⟨hp.1,hEdge.2.1,hp.2.2.1,hp.2.2.2.trans hEdge.2.2.2⟩
      obtain ⟨_,_,_,_,hLower,hUpper,_⟩ := HR uIn hu.2 huR p hpK
      have hv := (hRawI hp).2.2
      rw [abs_of_nonneg ((by linarith only [hp.2.2.1] : 0 ≤ (p.2-p.1)/4).trans hLower),
        abs_of_neg (hp.2.1.trans_lt (uEps_neg he))]
      linarith only [hUpper,hv,hp.2.2.1]
    refine ⟨hValue,hRadius.mono (union_subset hRawI hRawT),
      hScalar.mono (union_subset hRawI hRawT),?_⟩
    intro u hx
    have hp : (u,v u) ∈ I := ⟨hx.1,hx.2,(hG u hx).2.2.1,le_rfl⟩
    rw [Model2.partialV_subset hRawI hI hp (hScalar _ (hRawI hp))]
    calc
      _ ≤ B*|u|^(-1/2:ℝ)*|vCurveEps (b0c n) Λ eps u|^(-1/2:ℝ) := hBRows.2 u hx
      _ = B*|vCurveEps (b0c n) Λ eps u|^(-1/2:ℝ)*|u|^(-1/2:ℝ) := by ring
      _ ≤ _ := by gcongr

end CriticalCollapse.RrChainE
