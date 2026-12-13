module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.3 and §4.4): insertion of
the background data bounds into all ten checked monomials and the second
lapse product. A is the common background comparison constant; M is the
common product constant already established by the power-weight theorem.
The outgoing derivative denominator retains its positive lower bound. -/
theorem strip2Dt_boundedDataMonomials {A M T D P1 P2 P3 R2 R3 L1 L2 r rv r2 p p2 l1 : ℝ}
    (hA : 1 ≤ A) (hT : 0 < T) (hD : 0 < D)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hR2 : 0 ≤ R2) (hL1 : 0 ≤ L1)
    (hr : |r| ≤ A*T) (hrv0 : D/A ≤ rv) (hrv1 : rv ≤ A*D)
    (hr2 : |r2| ≤ A*R2) (hp : |p| ≤ A*P1) (hp2 : |p2| ≤ A*P2) (hl1 : |l1| ≤ A*L1)
    (hProducts :
      T*P1^2 ≤ M*R2 ∧ T*P1^3/D ≤ M*P2 ∧ D*P1^2 ≤ M*R3 ∧
      T*P1*P2 ≤ M*R3 ∧ T*P1^2*R2/D ≤ M*R3 ∧ T^2*P1^4/D ≤ M*R3 ∧
      P1^3 ≤ M*P3 ∧ T*P1^2*P2/D ≤ M*P3 ∧ T*P1^3*R2/D^2 ≤ M*P3 ∧
      T^2*P1^5/D^2 ≤ M*P3 ∧ T*P1^2*L1/D ≤ M*L2) :
    |r*p^2| ≤ M*A^3*R2 ∧
    |r*p^3/rv| ≤ M*A^5*P2 ∧
    |rv*p^2| ≤ M*A^3*R3 ∧
    |r*p*p2| ≤ M*A^3*R3 ∧
    |r*p^2*r2/rv| ≤ M*A^5*R3 ∧
    |r^2*p^4/rv| ≤ M*A^7*R3 ∧
    |p^3| ≤ M*A^3*P3 ∧
    |r*p^2*p2/rv| ≤ M*A^5*P3 ∧
    |r*p^3*r2/rv^2| ≤ M*A^7*P3 ∧
    |r^2*p^5/rv^2| ≤ M*A^9*P3 ∧
    |r*p^2*l1/rv| ≤ M*A^5*L2 := by
  have hA0 : 0 < A := by linarith only [hA]
  have hrv : 0 < rv := (div_pos hD hA0).trans_le hrv0
  obtain ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11⟩ := hProducts
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      |r*p^2| = |r| * |p| ^2 := by rw [abs_mul,abs_pow]
      _ ≤ (A*T)*(A*P1)^2 := by gcongr
      _ = A^3*(T*P1^2) := by ring
      _ ≤ A^3*(M*R2) := by gcongr
      _ = _ := by ring
  · calc
      |r*p^3/rv| = |r| * |p| ^3/rv := by rw [abs_div,abs_mul,abs_pow,abs_of_pos hrv]
      _ ≤ (A*T)*(A*P1)^3/(D/A) := by gcongr
      _ = A^5*(T*P1^3/D) := by field_simp
      _ ≤ A^5*(M*P2) := by gcongr
      _ = _ := by ring
  · calc
      |rv*p^2| = rv* |p| ^2 := by rw [abs_mul,abs_pow,abs_of_pos hrv]
      _ ≤ (A*D)*(A*P1)^2 := by gcongr
      _ = A^3*(D*P1^2) := by ring
      _ ≤ A^3*(M*R3) := by gcongr
      _ = _ := by ring
  · calc
      |r*p*p2| = |r| * |p| * |p2| := by rw [abs_mul,abs_mul]
      _ ≤ (A*T)*(A*P1)*(A*P2) := by gcongr
      _ = A^3*(T*P1*P2) := by ring
      _ ≤ A^3*(M*R3) := by gcongr
      _ = _ := by ring
  · calc
      |r*p^2*r2/rv| = |r| * |p| ^2* |r2| /rv := by rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos hrv]
      _ ≤ (A*T)*(A*P1)^2*(A*R2)/(D/A) := by gcongr
      _ = A^5*(T*P1^2*R2/D) := by field_simp
      _ ≤ A^5*(M*R3) := by gcongr
      _ = _ := by ring
  · calc
      |r^2*p^4/rv| = |r| ^2* |p| ^4/rv := by rw [abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hrv]
      _ ≤ (A*T)^2*(A*P1)^4/(D/A) := by gcongr
      _ = A^7*(T^2*P1^4/D) := by field_simp
      _ ≤ A^7*(M*R3) := by gcongr
      _ = _ := by ring
  · calc
      |p^3| = |p| ^3 := abs_pow _ _
      _ ≤ (A*P1)^3 := by gcongr
      _ = A^3*P1^3 := by ring
      _ ≤ A^3*(M*P3) := by gcongr
      _ = _ := by ring
  · calc
      |r*p^2*p2/rv| = |r| * |p| ^2* |p2| /rv := by rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos hrv]
      _ ≤ (A*T)*(A*P1)^2*(A*P2)/(D/A) := by gcongr
      _ = A^5*(T*P1^2*P2/D) := by field_simp
      _ ≤ A^5*(M*P3) := by gcongr
      _ = _ := by ring
  · calc
      |r*p^3*r2/rv^2| = |r| * |p| ^3* |r2| /rv^2 := by rw [abs_div,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos hrv]
      _ ≤ (A*T)*(A*P1)^3*(A*R2)/(D/A)^2 := by gcongr
      _ = A^7*(T*P1^3*R2/D^2) := by field_simp
      _ ≤ A^7*(M*P3) := by gcongr
      _ = _ := by ring
  · calc
      |r^2*p^5/rv^2| = |r| ^2* |p| ^5/rv^2 := by rw [abs_div,abs_mul,abs_pow,abs_pow,abs_pow,abs_of_pos hrv]
      _ ≤ (A*T)^2*(A*P1)^5/(D/A)^2 := by gcongr
      _ = A^9*(T^2*P1^5/D^2) := by field_simp
      _ ≤ A^9*(M*P3) := by gcongr
      _ = _ := by ring
  · calc
      |r*p^2*l1/rv| = |r| * |p| ^2* |l1| /rv := by rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos hrv]
      _ ≤ (A*T)*(A*P1)^2*(A*L1)/(D/A) := by gcongr
      _ = A^5*(T*P1^2*L1/D) := by field_simp
      _ ≤ A^5*(M*L2) := by gcongr
      _ = _ := by ring

end CriticalCollapse.RrChainC
