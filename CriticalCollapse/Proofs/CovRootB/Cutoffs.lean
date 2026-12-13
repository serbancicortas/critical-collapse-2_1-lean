module

public import CriticalCollapse.Proofs.BpTheta2.BPTheta
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Filter Topology

/-- Graph node COV-CUT0 (COVERING L.232–238), analytic cutoff clauses:
the two COV-GAP instances give the strict outer gap, the outgoing segment,
and a two-sided C3 neighbourhood of the interior radial endpoint.
B0-MAIN's application is kept as a separate predecessor obligation. -/
theorem covCut0_geometry_of_inputs {u Vflat V0 kappa c : ℝ} {r : ℝ → ℝ}
    {phiZero : ℝ → ℝ} (hu : u < 0) (hkappa : 0 < kappa)
    (hflat : 0 < Vflat) (hwidth : Vflat < V0)
    (hB0_RPOS : |u| / 2 ≤ r 0)
    (hCOV_GAP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      (kappa / 4) * (b - a) * |u| ^ (c^2 + 2) ≤ r b - r a ∧
      r b - r a ≤ kappa * (b - a) * |u| ^ (c^2 + 2))
    (hB0_DATA : ContDiffOn ℝ 3 phiZero (Icc 0 (r V0))) :
    r Vflat < r V0 ∧
    (kappa / 4) * (V0 - Vflat) * |u| ^ (c^2 + 2) ≤ r V0 - r Vflat ∧
    ContDiffOn ℝ 3 phiZero (Icc 0 (r Vflat)) ∧
    ContDiffAt ℝ 3 phiZero (r Vflat) ∧
    2 * r 0 < 2 * r Vflat ∧
    (kappa / 2) * Vflat * |u| ^ (c^2 + 2) ≤ 2 * r Vflat - 2 * r 0 ∧
    (2 * r 0, 2 * r 0) ≠ (2 * r Vflat, 2 * r Vflat) ∧
    ({2 * r 0} ×ˢ Ioc (2 * r 0) (2 * r Vflat)).Nonempty := by
  have hpow : 0 < |u| ^ (c^2 + 2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have hgap := (hCOV_GAP Vflat V0 hflat.le hwidth le_rfl).1
  have hinner := (hCOV_GAP 0 Vflat le_rfl hflat hwidth.le).1
  simp only [sub_zero] at hinner
  have houterPos : 0 < (kappa / 4) * (V0 - Vflat) * |u| ^ (c^2 + 2) := by positivity
  have hinnerPos : 0 < (kappa / 4) * Vflat * |u| ^ (c^2 + 2) := by positivity
  have hr : r Vflat < r V0 := by linarith
  have hri : 0 < r Vflat := by linarith [abs_nonneg u]
  have hv : 2 * r 0 < 2 * r Vflat := by linarith
  refine ⟨hr, hgap, hB0_DATA.mono (Icc_subset_Icc le_rfl hr.le),
    hB0_DATA.contDiffAt (Icc_mem_nhds hri hr), hv, ?_, ?_, ?_⟩
  · nlinarith [hinner]
  · intro heq
    have := congrArg Prod.fst heq
    exact hv.ne this
  · exact ⟨(2 * r 0, 2 * r Vflat), rfl, hv, le_rfl⟩

/-- Graph node COV-CUTplus (COVERING L.242–248), cutoff and support:
COV-GAP and B0-RPOS give BP's radial interval. The source profile is supported
above rhoStar on its data carrier [0,rIn]; its global extension is not
asserted to vanish beyond rIn. BP-theta's cone radius is unchanged for all
nonnegative parameters. -/
theorem covCutplus_of_inputs {u Vflat V0 kappa c : ℝ} {r : ℝ → ℝ}
    {phiZero : ℝ → ℝ} (hu : u < 0) (hkappa : 0 < kappa)
    (hflat : 0 < Vflat) (hwidth : Vflat ≤ V0)
    (hB0_RPOS : |u| / 2 ≤ r 0)
    (hCOV_GAP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      (kappa / 4) * (b - a) * |u| ^ (c^2 + 2) ≤ r b - r a ∧
      r b - r a ≤ kappa * (b - a) * |u| ^ (c^2 + 2)) :
    (0 < |u| / 2 ∧ |u| / 2 ≤ r 0 ∧ r 0 < r Vflat ∧
      (kappa / 4) * Vflat * |u| ^ (c^2 + 2) ≤ r Vflat - r 0) ∧
    (r 0 < r Vflat ∧ r Vflat ≤ r V0) ∧
    Function.support (fun x : ℝ => if x ∈ Icc 0 (r Vflat) then Chi.profile 5 (r 0) x else 0)
      ⊆ Icc (r 0) (r Vflat) ∧
    (∀ lam : ℝ, 0 ≤ lam → ∀ v ∈ Icc 0 (2 * r Vflat),
      (BpTheta2.coneData (r Vflat) (BpTheta2.family phiZero (r 0) lam)).radius v =
        (BpTheta2.coneData (r Vflat) phiZero).radius v) ∧
    (∀ lam : ℝ, 0 ≤ lam →
      (BpTheta2.coneData (r Vflat) (BpTheta2.family phiZero (r 0) lam)).radius '' Icc 0 (2 * r Vflat) =
        Icc 0 (r Vflat)) := by
  have hpow : 0 < |u| ^ (c^2 + 2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have hgap := (hCOV_GAP 0 Vflat le_rfl hflat hwidth).1
  simp only [sub_zero] at hgap
  have hpos : 0 < (kappa / 4) * Vflat * |u| ^ (c^2 + 2) := by positivity
  have hlt : r 0 < r Vflat := by linarith
  have hle : r Vflat ≤ r V0 := by
    rcases hwidth.eq_or_lt with heq | hlt'
    · rw [heq]
    · have h := (hCOV_GAP Vflat V0 hflat.le hlt' le_rfl).1
      have hp : 0 ≤ (kappa / 4) * (V0 - Vflat) * |u| ^ (c^2 + 2) := by positivity
      linarith
  refine ⟨⟨div_pos (abs_pos.mpr hu.ne) (by norm_num), hB0_RPOS, hlt, hgap⟩, ⟨hlt, hle⟩, ?_, ?_, ?_⟩
  · intro x hx
    change (if x ∈ Icc 0 (r Vflat) then Chi.profile 5 (r 0) x else 0) ≠ 0 at hx
    by_cases hxI : x ∈ Icc 0 (r Vflat)
    · refine ⟨?_, hxI.2⟩
      by_contra h
      have hz := Chi.profile_eq_zero_of_le 5 (le_of_not_ge h)
      exact hx (by rw [ite_eq_left hxI, hz])
    · exact (hx (by rw [ite_eq_right hxI])).elim
  · intro lam _ v _
    rfl
  · intro lam _
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      change 0 ≤ v / 2 ∧ v / 2 ≤ r Vflat
      constructor <;> linarith [hv.1, hv.2]
    · intro hx
      refine ⟨2 * x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      change 2 * x / 2 = x
      ring

/-- Graph node COV-CUTm (COVERING L.283–298), gap/margin clauses:
the supplied exterior error is absorbed into half the background gap, and
the C0-minus error gives W0 < 2rIn. Powers retain the source exponents. -/
theorem covCutm_margins_of_inputs {u Vsharp Vflat V0 kappa c eta Cd Cc eps : ℝ}
    {r re : ℝ → ℝ}
    (hu : u < 0) (hkappa : 0 < kappa) (hsharp : 0 < Vsharp)
    (hflat : Vflat = Vsharp / 2) (hwidth : Vsharp ≤ V0)
    (hCd : 0 < Cd) (hCc : 0 < Cc) (_heps : 0 ≤ eps)
    (heps2 : eps ≤ kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
    (heps3 : eps ≤ kappa * Vflat * |u| ^ eta / (8 * Cc))
    (hCOV_GAP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      (kappa / 4) * (b - a) * |u| ^ (c^2 + 2) ≤ r b - r a ∧
      r b - r a ≤ kappa * (b - a) * |u| ^ (c^2 + 2))
    (hBN05e : |re Vsharp - r Vsharp| ≤ Cd * eps * |u| ^ (c^2 + 2 - 2 * eta))
    (hRadiusC0 : |re 0 - r 0| ≤ Cc * eps * |u| ^ (c^2 + 2 - eta)) :
    let mu := (kappa / 16) * Vsharp * |u| ^ (c^2 + 2)
    0 < mu ∧ 2 * mu ≤ r Vsharp - r Vflat ∧
    r Vflat + mu ≤ re Vsharp ∧ 2 * mu ≤ r V0 - r Vflat ∧
    2 * re 0 < 2 * r Vflat := by
  dsimp only
  have huabs : 0 < |u| := abs_pos.mpr hu.ne
  have hp : 0 < |u| ^ (c^2 + 2) := Real.rpow_pos_of_pos huabs _
  have hflatpos : 0 < Vflat := by linarith
  have hflatlt : Vflat < Vsharp := by linarith
  have hg := (hCOV_GAP Vflat Vsharp hflatpos.le hflatlt hwidth).1
  have hg0 := (hCOV_GAP 0 Vflat le_rfl hflatpos (hflatlt.le.trans hwidth)).1
  simp only [sub_zero] at hg0
  have hgbg := (hCOV_GAP Vflat V0 hflatpos.le (hflatlt.trans_le hwidth) le_rfl).1
  have hp2 : |u| ^ (2 * eta) * |u| ^ (c^2 + 2 - 2 * eta) = |u| ^ (c^2 + 2) := by
    rw [← Real.rpow_add huabs]
    congr 1
    ring
  have hp3 : |u| ^ eta * |u| ^ (c^2 + 2 - eta) = |u| ^ (c^2 + 2) := by
    rw [← Real.rpow_add huabs]
    congr 1
    ring
  have he2 : Cd * eps * |u| ^ (c^2 + 2 - 2 * eta) ≤
      (kappa / 16) * Vsharp * |u| ^ (c^2 + 2) := by
    have h := (le_div_iff₀ (by positivity : 0 < 16 * Cd)).mp heps2
    have ht := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (abs_nonneg u) (c^2 + 2 - 2 * eta))
    rw [mul_assoc (kappa * Vsharp), hp2] at ht
    nlinarith
  have he3 : Cc * eps * |u| ^ (c^2 + 2 - eta) ≤
      (kappa / 8) * Vflat * |u| ^ (c^2 + 2) := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * Cc)).mp heps3
    have ht := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (abs_nonneg u) (c^2 + 2 - eta))
    rw [mul_assoc (kappa * Vflat), hp3] at ht
    nlinarith
  have her := (abs_le.mp hBN05e).1
  have hec := (abs_le.mp hRadiusC0).2
  have hroom : 0 ≤ kappa * (V0 - Vsharp) * |u| ^ (c^2 + 2) := by positivity
  have hmu : 0 < (kappa / 16) * Vsharp * |u| ^ (c^2 + 2) := by positivity
  rw [hflat] at hg hg0 hgbg he3 ⊢
  ring_nf at hg hg0 hgbg he2 he3 her hec hroom hmu ⊢
  exact ⟨hmu, by linarith, by linarith, by linarith, by linarith⟩

end CriticalCollapse.CovRootB
