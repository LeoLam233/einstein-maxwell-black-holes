import integration_tod3.RecoveryActualFlatKillingAffine
import integration_tod3.RecoveryActualRoundConeCenter
import integration_tod3.RecoveryActualMPOrientedFluxTwo

/-! A true developed affine Killing field tangent to its real
centered round levels cannot retain a spatial translation. In
the physical orientation its remaining three skew entries are
the axial vector of the original shift, including the zero
rotation case. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Metric Tod4 SpinClifford PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRecoverySkewAxis (A : SpaceModel→L[ℝ]SpaceModel) : Tangent :=
  ![(A (endUnitAxis 1)) 2,(A (endUnitAxis 2)) 0,(A (endUnitAxis 0)) 1]

theorem actual_recovery_skew_is_axial_cross
    (A : SpaceModel→L[ℝ]SpaceModel)
    (skew : ∀ i j : Ix3,(A (endUnitAxis i)) j+(A (endUnitAxis j)) i=0)
    (x : SpaceModel) :
    (A x).ofLp=cross3 (actualRecoverySkewAxis A) x.ofLp := by
  have full := congrArg A (sum_smul_endUnitAxis x)
  rw [map_sum] at full
  simp only [map_smul] at full
  have z (i : Ix3) : (A (endUnitAxis i)) i=0 := by linarith only [skew i i]
  have ne (i j : Ix3) : (A (endUnitAxis i)) j= -(A (endUnitAxis j)) i :=
    eq_neg_of_add_eq_zero_left (skew i j)
  funext i
  change (A x) i=cross3 (actualRecoverySkewAxis A) x.ofLp i
  have S : (∑ j : Ix3,x j*(A (endUnitAxis j)) i)=(A x) i := by
    let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have E := congrArg P full
    simp only [map_sum,map_smul,smul_eq_mul] at E
    exact E
  rw [←S,Fin.sum_univ_three]
  fin_cases i
  · change x 0*(A (endUnitAxis 0)) 0+x 1*(A (endUnitAxis 1)) 0+x 2*(A (endUnitAxis 2)) 0=
      (A (endUnitAxis 2)) 0*x 2-(A (endUnitAxis 0)) 1*x 1
    rw [z 0,ne 1 0]
    ring
  · change x 0*(A (endUnitAxis 0)) 1+x 1*(A (endUnitAxis 1)) 1+x 2*(A (endUnitAxis 2)) 1=
      (A (endUnitAxis 0)) 1*x 0-(A (endUnitAxis 1)) 2*x 2
    rw [z 1,ne 2 1]
    ring
  · change x 0*(A (endUnitAxis 0)) 2+x 1*(A (endUnitAxis 1)) 2+x 2*(A (endUnitAxis 2)) 2=
      (A (endUnitAxis 1)) 2*x 1-(A (endUnitAxis 2)) 0*x 0
    rw [z 2,ne 0 2]
    ring
theorem actual_recovery_centered_flat_Killing_has_no_translation
    (X : SpaceModel→SpaceModel) (A : SpaceModel→L[ℝ]SpaceModel) (b c : SpaceModel)
    (O : Set SpaceModel) (Oo : IsOpen O) (x : SpaceModel) (Ox : x∈O)
    (affine : ∀ y∈O,X y=A y+b)
    (skew : ∀ i j : Ix3,(A (endUnitAxis i)) j+(A (endUnitAxis j)) i=0)
    (tangent : ∀ y∈O,dot3 (y-c).ofLp (X y).ofLp=0) :
    b= -(A c) ∧ ∀ y∈O,(X y).ofLp=cross3 (actualRecoverySkewAxis A) (y-c).ofLp := by
  let u := A c+b
  have dec (y : SpaceModel) (hy : y∈O) : X y=A (y-c)+u := by
    rw [affine y hy,map_sub]
    unfold u
    abel
  have quad (y : SpaceModel) : dot3 (y-c).ofLp (A (y-c)).ofLp=0 := by
    rw [actual_recovery_skew_is_axial_cross A skew]
    simp [dot3,cross3]
    ring
  let L : SpaceModel→L[ℝ]ℝ := ∑ i : Ix3,u i • PiLp.proj 2 (fun _ : Ix3=>ℝ) i
  have lr (v : SpaceModel) : L v=dot3 v.ofLp u.ofLp := by
    unfold L dot3
    rw [Fin.sum_univ_three]
    change u 0*v 0+u 1*v 1+u 2*v 2=v 0*u 0+v 1*u 1+v 2*u 2
    ring
  have read (y : SpaceModel) (hy : y∈O) : L (y-c)=0 := by
    rw [lr]
    have T := tangent y hy
    rw [dec y hy] at T
    have E : dot3 (y-c).ofLp (A (y-c)+u).ofLp=
        dot3 (y-c).ofLp (A (y-c)).ofLp+dot3 (y-c).ofLp u.ofLp := by
      unfold dot3
      simp only [PiLp.add_apply]
      ring
    rwa [E,quad,zero_add] at T
  have ev : (fun y=>L (y-c))=ᶠ[𝓝 x](fun _=>(0:ℝ)) :=
    (Oo.eventually_mem Ox).mono read
  have D := (L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const c)).fderiv
  change fderiv ℝ (fun y=>L (y-c)) x=L.comp (ContinuousLinearMap.id ℝ SpaceModel) at D
  have Zo : L=0 := by
    rw [ContinuousLinearMap.comp_id] at D
    exact D.symm.trans (ev.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv))
  have u0 : u=0 := by
    ext i
    have s : L (endUnitAxis i)=u i := by
      rw [lr]
      fin_cases i <;> simp [dot3,endUnitAxis]
    rw [Zo,zero_apply] at s
    exact s.symm
  have bA : b= -(A c) := eq_neg_of_add_eq_zero_right u0
  refine ⟨bA,fun y hy=>?_⟩
  rw [dec y hy,u0,add_zero,actual_recovery_skew_is_axial_cross A skew]

#print axioms actual_recovery_skew_is_axial_cross
#print axioms actual_recovery_centered_flat_Killing_has_no_translation
end
end EMClassification.Tod3.Recovery
