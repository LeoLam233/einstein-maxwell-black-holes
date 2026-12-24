import C30RSeatHorizontalGraphNormal
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
def c30rGraphTangentColumn (p:Ix3→ℝ) (j:Ix3):SpaceTimeModel:=eAxis j.succ+p j • eAxis 0
def c30rGraphSpatialShift (G:Cov2) (p:GraphSlopeField) (z:SpaceTimeModel) (i:Ix3):ℝ:=
  -(Real.sqrt (stationaryGraphPressure G p z))⁻¹*stationaryGraphNormalCoord G p z i.succ

theorem c30rGraphTimeReallySplitsIntoNormalAndShift (G:Cov2) (p:GraphSlopeField) (z:SpaceTimeModel)
    (sy:(G z).transpose=G z) (hp:0<stationaryGraphPressure G p z) :
    let n:=stationaryGraphNormalCoord G p z
    let N:=(Real.sqrt (stationaryGraphPressure G p z))⁻¹
    eAxis 0=N • n+∑ i,c30rGraphSpatialShift G p z i • c30rGraphTangentColumn (p z) i := by
  intro n N
  let α:=actualFillingTimeGraphConormal (p z)
  obtain ⟨unit,full⟩:=c30rEveryTangentReadsRaisedNormal G p z sy hp
  have con:N*(n 0-∑i:Ix3,p z i*n i.succ)=1:=by
    have zn := (full n).symm.trans unit
    change -N*(α ⬝ᵥ (fun i=>n i))= -1 at zn
    rw [dotProduct,Fin.sum_univ_succ] at zn
    simp only [α,actualFillingTimeGraphConormal,Fin.cases_zero,Fin.cases_succ,one_mul,neg_mul,Finset.sum_neg_distrib] at zn
    linarith only [zn]
  have col0 (i:Ix3):c30rGraphTangentColumn (p z) i 0=p z i:=by
    change (if (0:Ix4)=i.succ then 1 else 0)+p z i * (if (0:Ix4)=0 then 1 else 0)=_
    simp [Ne.symm (Fin.succ_ne_zero i)]
  have cols (i k:Ix3):c30rGraphTangentColumn (p z) i k.succ=if k=i then 1 else 0:=by
    change (if k.succ=i.succ then 1 else 0)+p z i*(if k.succ=0 then 1 else 0)=_
    simp
  have ea (i j:Ix4):eAxis i j=if j=i then (1:ℝ) else 0:=rfl
  have rd(k:Ix4):axisRead k (N • n+∑ i,c30rGraphSpatialShift G p z i • c30rGraphTangentColumn (p z) i)=
      N*n k+∑ i,c30rGraphSpatialShift G p z i*c30rGraphTangentColumn (p z) i k:=by
    simp only [map_add,map_smul,map_sum,smul_eq_mul];rfl
  ext k
  refine Eq.trans ?_ (rd k).symm
  refine Fin.cases ?_ (fun j=>?_) k
  · simp only [ea,if_pos,col0]
    change 1=N*n 0+∑ i,(-N*n i.succ)*p z i
    have lin:(∑ i,(-N*n i.succ)*p z i)= -N*∑ i,p z i*n i.succ:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring
    rw [lin]
    linarith only [con]
  · simp only [ea,Fin.succ_ne_zero,if_false,cols,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    change 0=N*n j.succ+-N*n j.succ
    ring

theorem c30rTrueTangentColumnOfHeight (w:SpaceModel→ℝ) (b:SpaceModel) (wd:DifferentiableAt ℝ w b) (i:Ix3) :
    fderiv ℝ (c30rHeightPoint w) b (endUnitAxis i)=c30rGraphTangentColumn (c30rHeightSlope w (c30rHeightPoint w b)) i := by
  rw [show fderiv ℝ (c30rHeightPoint w) b (endUnitAxis i)=actualAxisRepack.symm (fderiv ℝ w b (endUnitAxis i),endUnitAxis i)
        from actualGraph_same_tilted_repack_immersion_true_differential w b _ wd]
  have sl:c30rHeightSlope w (c30rHeightPoint w b) i=fderiv ℝ w b (endUnitAxis i):=by
    unfold c30rHeightSlope;rw [c30rHeightPoint_spatial]
  apply actualAxisRepack.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,c30rGraphTangentColumn,map_add,map_smul,actual_axisRepack_axis0,sl]
  have sp:actualAxisRepack (eAxis i.succ)=(0,endUnitAxis i):=by
    apply Prod.ext
    · change (if (0:Ix4)=i.succ then (1:ℝ) else 0)=0;simp [Ne.symm (Fin.succ_ne_zero i)]
    · ext k;simp [actualAxisRepack,actualAxisRepackLinear,eAxis,endUnitAxis,eq_comm]
  rw [sp]
  simp

#print axioms c30rGraphTimeReallySplitsIntoNormalAndShift
#print axioms c30rTrueTangentColumnOfHeight
end
end EMClassification.Tod4
