module

public import CriticalCollapse.Proofs.ExtOwnerC.Partitions
public import CriticalCollapse.Proofs.ExtOwnerC.WeightedJets
public import CriticalCollapse.Proofs.P51x289.Rpos

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P51E3-FDB: actual reciprocal
and lapse V-jets obey both bounds with the exact source partition sums.
The full BASE conclusion is retained, and RPOS is proved from it. -/
theorem p51e3Fdb_of_inputs (n k : ℕ) (Λ κ C_B uIn V₀ : ℝ) (hC_B : 1 ≤ C_B)
    (hV₀ : 0 < V₀)
    (hcut : |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))))
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hs : IsDoubleNullSolution k Λ (P51x289.exterior uIn V₀) Ω2 r φ) :
    let D := P51x289.exterior uIn V₀
    let w := Elem.b0c n^2+1
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w)))  →
    ∀ m ≤ k, ∀ p ∈ D,
      |((partialV D)^[m] (fun q => (r q)⁻¹)) p| ≤
        fdbReciprocalCoefficient C_B m*|p.1|^((m:ℝ)*w-1) ∧
      |((partialV D)^[m] Ω2) p| ≤
        fdbLapseCoefficient C_B m*|p.1|^(w-1+(m:ℝ)*w) := by
  dsimp only
  intro hBase
  let D := P51x289.exterior uIn V₀
  let J := Icc 0 V₀
  let w := Elem.b0c n^2+1
  have hJn : J.Nontrivial := ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩
  have hJU := Calc.uniqueDiffOn_of_ordConnected ordConnected_Icc hJn
  have hcollar := P51x289.p51e3Rpos_of_inputs n k κ C_B uIn V₀ hC_B hcut Ω2 r φ hBase
  have hrpos : ∀ p ∈ D, 0 < r p := by
    intro p hp
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hp.1.2.ne) (by norm_num)) (hcollar p hp).1
  have hΩpos : ∀ p ∈ D, 0 < Ω2 p := hs.2.2.2.2.2.1
  have hrk : ContDiffOn ℝ k r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have hlog : ContDiffOn ℝ k (fun q => Real.log (Ω2 q)) D :=
    hs.2.2.1.log (fun q hq => (hΩpos q hq).ne')
  intro m hm p hp
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.ne
  have htrace : ∀ V ∈ J, (p.1,V) ∈ D := fun V hV => ⟨hp.1,hV⟩
  have hpow (j : ℕ) : (|p.1|^w)^j = |p.1|^((j:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]; congr 1; ring
  constructor
  · let f := fun V => r (p.1,V)
    have hf : ContDiffOn ℝ m f J :=
      (hrk.of_le (by exact_mod_cast hm)).comp (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hb := fdb_reciprocal_partition hJU hp.2 hf
      (fun V hV => hrpos _ (htrace V hV)) hx (hcollar p hp).1
      (by
        intro j hj hjm
        rw [← Bt233.iterate_partialV_trace hJU hs.2.1 htrace j
          (hrk.of_le (by exact_mod_cast (hjm.trans hm))) p.2 hp.2, hpow]
        calc
          _ ≤ C_B*|p.1|^((j:ℝ)*w+1) := (hBase p hp).2.2.2.2.2.2.1 j (by omega)
          _ = (C_B*|p.1|)*|p.1|^((j:ℝ)*w) := by rw [Real.rpow_add hx,Real.rpow_one]; ring)
    dsimp only [f] at hb
    rw [← Bt233.iterate_partialV_trace (f := fun q => (r q)⁻¹) hJU hs.2.1 htrace m
      ((hrk.inv (fun q hq => (hrpos q hq).ne')).of_le (by exact_mod_cast hm)) p.2 hp.2, hpow] at hb
    calc
      _ ≤ (fdbReciprocalCoefficient C_B m/|p.1|)*|p.1|^((m:ℝ)*w) := hb
      _ = _ := by
        rw [show (m:ℝ)*w-1 = (m:ℝ)*w+(-1:ℝ) by ring,
          Real.rpow_add hx, Real.rpow_neg_one]
        ring
  · let f := fun V => Real.log (Ω2 (p.1,V))
    have hf : ContDiffOn ℝ m f J :=
      (hlog.of_le (by exact_mod_cast hm)).comp (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hb := fdb_exponential_partition hJU hp.2 hf (by linarith : 0 ≤ C_B)
      (by positivity : 0 ≤ |p.1|^(w-1))
      (by dsimp [f]; rw [Real.exp_log (hΩpos p hp)]; exact (hBase p hp).2.2.2.2.2.2.2.1.2)
      (by
        intro j hj hjm
        rw [← Bt233.iterate_partialV_trace hJU hs.2.1 htrace j
          (hlog.of_le (by exact_mod_cast (hjm.trans hm))) p.2 hp.2,hpow]
        exact (hBase p hp).2.2.2.2.2.2.2.2 j hj (hjm.trans hm))
    have he : EqOn (fun V => Real.exp (f V)) (fun V => Ω2 (p.1,V)) J := by
      intro V hV
      exact Real.exp_log (hΩpos _ (htrace V hV))
    rw [iteratedDerivWithin_congr he hp.2,
      ← Bt233.iterate_partialV_trace hJU hs.2.1 htrace m
        (hs.2.2.1.of_le (by exact_mod_cast hm)) p.2 hp.2,hpow,
      mul_assoc, ← Real.rpow_add hx] at hb
    exact hb

end CriticalCollapse.ExtOwnerC
