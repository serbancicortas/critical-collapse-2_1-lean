module

public import CriticalCollapse.Proofs.BnChainB.AlgebraBounds

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-TU, triangular second-jet source estimate
(BNCD-CLOSE §3.6). The differentiated scalar source is affine in the
unknown second ingoing jets. Its coefficients are bounded on the
compact box of zeroth/first jets; no second-jet bound is assumed. -/
theorem bncdTU_second_source_polynomials (Λ m M : ℝ) (hm : 0 < m) (hM : 1 ≤ M) :
    ∃ A > 0, ∃ B > 0, ∀ x : Fin 11 → ℝ,
      (∀ i : Fin 11, i.val < 8 → |x i| ≤ M) → m ≤ x 0 →
      let G := -(x 2*x 6+x 5*x 3)/(2*x 0)
      |(Λ/2)*x 1*(x 0*x 7+x 5)|+
      |-((Λ/2)*x 1*x 0*x 6+x 2*x 9+x 8*x 3+x 5*G)/(2*x 0)+
        x 5*(x 2*x 6+x 5*x 3)/(2*(x 0)^2)|+
      |-G*x 6-x 3*x 9+(Λ/2)*x 1*x 7| ≤ A*(|x 8|+|x 9|)+B := by
  obtain ⟨N,hN,hbox⟩ := bncdALG_polynomial_bounds Λ m M hm (by linarith)
  refine ⟨4*N,by positivity,3*N,by positivity,?_⟩
  intro x hx hr
  let base (a b : ℝ) : Fin 11 → ℝ := fun i =>
    if i.val = 8 then a else if i.val = 9 then b else if i.val = 10 then 0 else x i
  let G (y : Fin 11 → ℝ) := -(y 2*y 6+y 5*y 3)/(2*y 0)
  let R (y : Fin 11 → ℝ) := (Λ/2)*y 1*(y 0*y 7+y 5)
  let P (y : Fin 11 → ℝ) :=
    -((Λ/2)*y 1*y 0*y 6+y 2*y 9+y 8*y 3+y 5*G y)/(2*y 0)+
      y 5*(y 2*y 6+y 5*y 3)/(2*(y 0)^2)
  let W (y : Fin 11 → ℝ) := -G y*y 6-y 3*y 9+(Λ/2)*y 1*y 7
  have hunit (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      |R (base a b)| ≤ N ∧ |P (base a b)| ≤ N ∧ |W (base a b)| ≤ N := by
    have hbase : ∀ i, |base a b i| ≤ M := by
      intro i
      dsimp [base]
      split_ifs with h8 h9 h10
      · exact ha.trans hM
      · exact hb.trans hM
      · simpa using (show (0 : ℝ) ≤ M by linarith)
      · exact hx i (by omega)
    have hh := hbox (base a b) hbase (by simpa [base] using hr)
    exact ⟨hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1⟩
  obtain ⟨hR,hP0,hW0⟩ := hunit 0 0 (by norm_num) (by norm_num)
  obtain ⟨_,hP8,hW8⟩ := hunit 1 0 (by norm_num) (by norm_num)
  obtain ⟨_,hP9,hW9⟩ := hunit 0 1 (by norm_num) (by norm_num)
  have hRident : R x = R (base 0 0) := by simp [R,base]
  have hPident : P x = P (base 0 0)+
      x 8*(P (base 1 0)-P (base 0 0))+x 9*(P (base 0 1)-P (base 0 0)) := by
    simp [P,G,base]
    ring
  have hWident : W x = W (base 0 0)+
      x 8*(W (base 1 0)-W (base 0 0))+x 9*(W (base 0 1)-W (base 0 0)) := by
    simp [W,G,base]
    ring
  have haffine (F : (Fin 11 → ℝ) → ℝ)
      (h0 : |F (base 0 0)| ≤ N) (h8 : |F (base 1 0)| ≤ N) (h9 : |F (base 0 1)| ≤ N)
      (hi : F x = F (base 0 0)+
        x 8*(F (base 1 0)-F (base 0 0))+x 9*(F (base 0 1)-F (base 0 0))) :
      |F x| ≤ N+2*N*(|x 8|+|x 9|) := by
    rw [hi]
    calc
      _ ≤ |F (base 0 0)|+|x 8| * |F (base 1 0)-F (base 0 0)|+
          |x 9| * |F (base 0 1)-F (base 0 0)| := by
        have hh := abs_add_le
          (F (base 0 0)+x 8*(F (base 1 0)-F (base 0 0)))
          (x 9*(F (base 0 1)-F (base 0 0)))
        have hfirst := abs_add_le (F (base 0 0)) (x 8*(F (base 1 0)-F (base 0 0)))
        simpa only [abs_mul] using hh.trans (add_le_add hfirst le_rfl)
      _ ≤ N+|x 8| *(N+N)+|x 9| *(N+N) := by
        gcongr
        · exact (abs_sub _ _).trans (add_le_add h8 h0)
        · exact (abs_sub _ _).trans (add_le_add h9 h0)
      _ = N+2*N*(|x 8|+|x 9|) := by ring
  have hp := haffine P hP0 hP8 hP9 hPident
  have hw := haffine W hW0 hW8 hW9 hWident
  change |R x|+|P x|+|W x| ≤ _
  rw [hRident]
  linarith

/-- Graph node BNCD-TU, source derivative identities (BNCD-CLOSE
§3.6). The first xi derivatives of the three actual transport sources
are the mixed second-xi field identities already derived from the
frozen equations. This avoids any extra PDE-remainder premise. -/
theorem bncdTU_first_source_identities {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => (Λ/2)*Ω q*r q) p =
      (Λ/2)*Ω p*(r p*partialV D (fun q => Real.log (Ω q)) p+partialV D r p) ∧
    partialV D (scalarWaveSource D r φ) p =
      -((Λ/2)*Ω p*r p*partialV D φ p+
        partialU D r p*partialV D (partialV D φ) p+
        partialV D (partialV D r) p*partialU D φ p+
        partialV D r p*scalarWaveSource D r φ p)/(2*r p)+
        partialV D r p*(partialU D r p*partialV D φ p+
          partialV D r p*partialU D φ p)/(2*(r p)^2) ∧
    partialV D (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q) p =
      -scalarWaveSource D r φ p*partialV D φ p-
        partialU D φ p*partialV D (partialV D φ) p+
        (Λ/2)*Ω p*partialV D (fun q => Real.log (Ω q)) p := by
  have hD := hs.2.1
  have hlog : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hR : EqOn (fun q => (Λ/2)*Ω q*r q) (partialU D (partialV D r)) D :=
    fun q hq => (bncdALG_first_identities hs hq (hr q hq)).1.symm
  have hP : EqOn (scalarWaveSource D r φ) (partialU D (partialV D φ)) D :=
    fun q hq => (bncdALG_first_identities hs hq (hr q hq)).2.1.symm
  have hW : EqOn (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q)
      (partialU D (partialV D (fun q => Real.log (Ω q)))) D :=
    fun q hq => (bncdALG_first_identities hs hq (hr q hq)).2.2.symm
  refine ⟨?_,?_,?_⟩
  · rw [Calc.partialV_congr hR hp,Calc.partialV_partialU_comm hD hcl
      (Calc.contDiffOn_partialV hD (hs.2.2.2.1.of_le (by norm_num))) hp]
    exact bncdALG_radius_second hs hcl hp
  · rw [Calc.partialV_congr hP hp,Calc.partialV_partialU_comm hD hcl
      (Calc.contDiffOn_partialV hD hs.2.2.2.2.1) hp]
    exact bncdALG_scalar_second hs hcl hp (hr p hp)
  · rw [Calc.partialV_congr hW hp,Calc.partialV_partialU_comm hD hcl
      (Calc.contDiffOn_partialV hD hlog) hp]
    exact bncdALG_log_lapse_second hs hcl hp (hr p hp)

/-- Graph node BNCD-TU, actual second-jet remainder bound
(BNCD-CLOSE §3.6). A and B precede all solutions and points. Only
zeroth/first field bounds and the radius lower bound enter; second
xi jets remain on the right with a linear coefficient for Gronwall. -/
theorem bncdTU_second_source_bound (Λ m M : ℝ) (hm : 0 < m) (hM : 1 ≤ M) :
    ∃ A > 0, ∃ B > 0, ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) →
      (∀ p ∈ D, m ≤ r p) →
      (∀ p ∈ D, |r p| ≤ M ∧ |Ω p| ≤ M ∧ |partialU D r p| ≤ M ∧
        |partialU D φ p| ≤ M ∧ |partialV D r p| ≤ M ∧ |partialV D φ p| ≤ M ∧
        |partialV D (fun q => Real.log (Ω q)) p| ≤ M) →
      ∀ p ∈ D,
      |partialV D (fun q => (Λ/2)*Ω q*r q) p|+
      |partialV D (scalarWaveSource D r φ) p|+
      |partialV D (fun q => -partialU D φ q*partialV D φ q+(Λ/2)*Ω q) p| ≤
        A*(|partialV D (partialV D r) p|+|partialV D (partialV D φ) p|)+B := by
  obtain ⟨A,hA,B,hB,hpoly⟩ := bncdTU_second_source_polynomials Λ m M hm hM
  refine ⟨A,hA,B,hB,?_⟩
  intro D Ω r φ hs hcl hr hb p hp
  let x : Fin 11 → ℝ := ![r p,Ω p,partialU D r p,partialU D φ p,0,
    partialV D r p,partialV D φ p,partialV D (fun q => Real.log (Ω q)) p,
    partialV D (partialV D r) p,partialV D (partialV D φ) p,0]
  have hM0 : 0 ≤ M := by linarith
  have hx : ∀ i : Fin 11, i.val < 8 → |x i| ≤ M := by
    intro i hi
    obtain ⟨hrb,hΩb,hur,hup,hvr,hvp,hvw⟩ := hb p hp
    fin_cases i <;> simp_all [x]
  have hval := hpoly x hx (by simpa [x] using hr p hp)
  have hid := bncdTU_first_source_identities hs hcl
    (fun q hq => (hm.trans_le (hr q hq)).ne') hp
  rw [hid.1,hid.2.1,hid.2.2]
  simpa [x,scalarWaveSource] using hval

end CriticalCollapse.BnChainB
