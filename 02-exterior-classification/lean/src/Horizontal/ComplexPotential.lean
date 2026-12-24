import C30RSeatHorizontalGaussSkew
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- True contraction of a registered complex Maxwell form with the
registered clock, evaluated on the ACTUAL pushed-forward vector. -/
def c30rComplexPhysicalClockRow (Z:SpaceTimeModel→Two) (x u:SpaceTimeModel):ℂ:=∑i:Ix4,u i • Z x 0 i

theorem c30rComplexPotentialDifferentialOnEachActualVector (φ:SpaceTimeModel→ℂ) (Z:SpaceTimeModel→Two) (x u:SpaceTimeModel)
    (row:iTwo (realToComplexSlot stationTime) (Z x)=chartPotentialOne φ x):
    fderiv ℝ φ x u=c30rComplexPhysicalClockRow Z x u := by
  have d(i:Ix4):fderiv ℝ φ x (eAxis i)=Z x 0 i:=by
    have e:=congrFun row i
    change (∑k:Ix4,(stationTime k:ℂ)*Z x k i)=fderiv ℝ φ x (eAxis i) at e
    simpa [Fin.sum_univ_succ,stationTime] using e.symm
  calc
    _=fderiv ℝ φ x (∑i,u i • eAxis i):=congrArg (fun v:SpaceTimeModel=>fderiv ℝ φ x v) (sum_smul_eAxis u).symm
    _=_:=by simp only [map_sum,map_smul,d,c30rComplexPhysicalClockRow]

theorem c30rActualComplexGradientReadsItsOwnHorizontalColumn
    (φ:SpaceTimeModel→ℂ) (Z:SpaceTimeModel→Two) (F:SpaceTimeModel→SpaceTimeModel)
    (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b) (a:ℝ) (k:ℂ)
    (e:SpaceTimeModel) (Y:ℝ) (i:Ix3)
    (fs:DifferentiableAt ℝ F (c30rHeightPoint w b)) (ph:DifferentiableAt ℝ φ (F (c30rHeightPoint w b)))
    (time:∀ (x:SpaceTimeModel) (t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (ec:e=fderiv ℝ (c30rHeightPoint w) b (endUnitAxis i)+Y • eAxis 0)
    (row:iTwo (realToComplexSlot stationTime) (Z (F (c30rHeightPoint w b)))=chartPotentialOne φ (F (c30rHeightPoint w b)))
    (alt:skew (Z (F (c30rHeightPoint w b)))):
    let z:=c30rHeightPoint w b
    fderiv ℝ (fun y=>a • φ (F (c30rHeightPoint w y))+k) b (endUnitAxis i)=
      a • c30rComplexPhysicalClockRow Z (F z) (fderiv ℝ F z e) := by
  intro z
  let I:=c30rHeightPoint w
  have ji:DifferentiableAt ℝ I b:=actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp b (wd.prodMk differentiableAt_id)
  have j0:=c30rTimeAffineClockColumn F time z fs
  have d0:fderiv ℝ φ (F z) (eAxis 0)=0:=by
    have d:=c30rComplexPotentialDifferentialOnEachActualVector φ Z (F z) (eAxis 0) row
    have aa:Z (F z) 0 0=0:=by linear_combination (1/2:ℂ)*(alt 0 0)
    rw [d];simp [c30rComplexPhysicalClockRow,eAxis,Fin.sum_univ_succ,aa]
  have je:=((ph.hasFDerivAt.comp b (fs.hasFDerivAt.comp b ji.hasFDerivAt)).const_smul a).add_const k
  change fderiv ℝ (fun y=>a • (φ∘F∘I) y+k) b (endUnitAxis i)=_
  have L:=je.fderiv
  change fderiv ℝ (fun y=>a • (φ∘F∘I) y+k) b=_ at L
  rw [L,←c30rComplexPotentialDifferentialOnEachActualVector φ Z (F z) _ row,ec,map_add,map_smul,j0,map_add,map_smul,d0,smul_zero,add_zero]
  rfl

#print axioms c30rActualComplexGradientReadsItsOwnHorizontalColumn
end
end EMClassification.Tod4

