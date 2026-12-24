import integration_tod3.RecoveryActualOriginalSpatialNormalChart
namespace EMClassification.Tod3.Recovery
open Tod4 Set Filter
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

def knActualSameSpatialScalarFirstJet (f g:SpaceModel→ℝ) (z:SpaceModel):Prop:=
  f z=g z ∧ ∃L:SpaceModel→L[ℝ]ℝ,HasFDerivAt f L z ∧ HasFDerivAt g L z

namespace knActualSameSpatialScalarFirstJet
variable {f g u v:SpaceModel→ℝ} {z:SpaceModel}

theorem common (d:DifferentiableAt ℝ f z):knActualSameSpatialScalarFirstJet f f z:=
  ⟨rfl,fderiv ℝ f z,d.hasFDerivAt,d.hasFDerivAt⟩

theorem constant {a:ℝ} (val:f z=a) (jet:HasFDerivAt f (0:SpaceModel→L[ℝ]ℝ) z):
    knActualSameSpatialScalarFirstJet f (fun _=>a) z:=
  ⟨val,0,jet,hasFDerivAt_const a z⟩

theorem add (A:knActualSameSpatialScalarFirstJet f g z) (B:knActualSameSpatialScalarFirstJet u v z):
    knActualSameSpatialScalarFirstJet (fun y=>f y+u y) (fun y=>g y+v y) z:=by
  obtain ⟨h,k,p,q⟩:=A;obtain ⟨t,j,r,s⟩:=B
  exact ⟨congrArg₂ (·+·) h t,_,p.add r,q.add s⟩

theorem sub (A:knActualSameSpatialScalarFirstJet f g z) (B:knActualSameSpatialScalarFirstJet u v z):
    knActualSameSpatialScalarFirstJet (fun y=>f y-u y) (fun y=>g y-v y) z:=by
  obtain ⟨h,k,p,q⟩:=A;obtain ⟨t,j,r,s⟩:=B
  exact ⟨congrArg₂ (·-·) h t,_,p.sub r,q.sub s⟩

theorem mul (A:knActualSameSpatialScalarFirstJet f g z) (B:knActualSameSpatialScalarFirstJet u v z):
    knActualSameSpatialScalarFirstJet (fun y=>f y*u y) (fun y=>g y*v y) z:=by
  obtain ⟨h,k,p,q⟩:=A;obtain ⟨t,j,r,s⟩:=B
  refine ⟨congrArg₂ (·*·) h t,f z • j + u z • k,p.mul r,?_⟩
  rw [h,t]
  exact q.mul s

theorem div_const (A:knActualSameSpatialScalarFirstJet f g z) (b:ℝ):
    knActualSameSpatialScalarFirstJet (fun y=>f y/b) (fun y=>g y/b) z:=by
  simpa only [div_eq_mul_inv] using A.mul (common (differentiableAt_const (b⁻¹)))

theorem fin3 {F G:Ix3→SpaceModel→ℝ} (A:∀i,knActualSameSpatialScalarFirstJet (F i) (G i) z):
    knActualSameSpatialScalarFirstJet (fun y=>∑i:Ix3,F i y) (fun y=>∑i:Ix3,G i y) z:=by
  simp only [Fin.sum_univ_three]
  exact ((A 0).add (A 1)).add (A 2)

theorem trueDerivative (A:knActualSameSpatialScalarFirstJet f g z):
    fderiv ℝ f z=fderiv ℝ g z:=by
  obtain ⟨_,_,a,b⟩:=A
  exact a.fderiv.trans b.fderiv.symm

end knActualSameSpatialScalarFirstJet
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.knActualSameSpatialScalarFirstJet.mul
#print axioms EMClassification.Tod3.Recovery.knActualSameSpatialScalarFirstJet.fin3
