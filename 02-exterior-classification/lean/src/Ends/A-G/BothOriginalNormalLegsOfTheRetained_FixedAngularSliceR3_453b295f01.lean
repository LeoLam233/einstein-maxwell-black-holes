import C30RSeatEndsOneEntireSignedAngularChartOfTheRealArmReadsTheSameTwoNormalColumnsAsEveryRecenteredMaterialChartAtAllNearbyAttainedLabelsR2
open Filter Set Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
local notation "Ω" => (ℝ×ℝ)
local notation "Z₀" => (ℝ×(ℝ×Ω))
local notation "E₀" => SpaceTimeModel
def actualWrittenNormalSlice (j:Z₀→M)(b:Ω)(v:Ω):M:=j (v.2,v.1,b)
def actualSignedArmNormalSlot (i:Bool):Ω:=if i then (1,0) else (0,1)
def actualSignedArmWrittenLeg (i:Bool):Z₀:=if i then (0,1,0) else (1,0,0)

/-- Three readings of a normal column are identical: full original
four-chart, written source of j, and the actual fixed-angle two-plane.
This also applies off centre in any sufficiently small material chart. -/
theorem the_physical_fixed_angle_normal_slice_and_the_full_signed_material_source_give_the_identical_two_original_columns
    (j:Z₀→M)(b:Ω)(sm:MDifferentiableAt 𝓘(ℝ,Z₀) STModel j (0,0,b)):
    let p:=b.1 • eAxis 2+b.2 • eAxis 3;let η:=fun z:E₀=>(z 1,z 0,z 2,z 3)
    let D:=mfderiv 𝓘(ℝ,E₀) STModel (j∘η) p;let F:=actualWrittenNormalSlice j b
    ∀i:Bool,
      (D (if i then eAxis 0 else eAxis 1):E₀)=mfderiv 𝓘(ℝ,Z₀) STModel j (0,0,b) (actualSignedArmWrittenLeg i) ∧
      (mfderiv 𝓘(ℝ,Ω) STModel F 0 (actualSignedArmNormalSlot i):E₀)=
        mfderiv 𝓘(ℝ,Z₀) STModel j (0,0,b) (actualSignedArmWrittenLeg i):=by
  classical
  intro p η D F
  let L:E₀→L[ℝ]Z₀:=(axisRead 1).prod ((axisRead 0).prod ((axisRead 2).prod (axisRead 3)))
  let B:Ω→L[ℝ]Z₀:=(ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0:Ω→L[ℝ]Ω))
  let φ:=fun r:Ω=>(r.2,r.1,b)
  have lin:η=(L:E₀→Z₀):=rfl
  have afr:φ=(fun r:Ω=>B r+(0,0,b)):=by
    funext r;ext <;> simp [φ,B]
  have p0:η p=((0:ℝ),0,b):=by ext <;> simp [η,p,eAxis]
  have φ0:φ 0=((0:ℝ),0,b):=rfl
  have fη:HasFDerivAt η L p:=lin.symm ▸ L.hasFDerivAt
  have fφ:HasFDerivAt φ B 0:=by rw [afr];exact B.hasFDerivAt.add_const _
  have tη:MDifferentiableAt 𝓘(ℝ,E₀) 𝓘(ℝ,Z₀) η p:=mdifferentiableAt_iff_differentiableAt.mpr fη.differentiableAt
  have tφ:MDifferentiableAt 𝓘(ℝ,Ω) 𝓘(ℝ,Z₀) φ 0:=mdifferentiableAt_iff_differentiableAt.mpr fφ.differentiableAt
  let written:=fun z:Z₀=>fun w:Z₀=>(mfderiv 𝓘(ℝ,Z₀) STModel j z w:E₀)
  intro i
  let u:E₀:=if i then eAxis 0 else eAxis 1
  have lk:L u=actualSignedArmWrittenLeg i:=by cases i <;> ext <;> simp [L,u,actualSignedArmWrittenLeg,axisRead,eAxis]
  have bk:B (actualSignedArmNormalSlot i)=actualSignedArmWrittenLeg i:=by cases i <;> simp [B,actualSignedArmNormalSlot,actualSignedArmWrittenLeg]
  have sj:MDifferentiableAt 𝓘(ℝ,Z₀) STModel j (η p):=p0.symm ▸ sm
  have chain:=mfderiv_comp_apply p sj tη u
  have chain':mfderiv 𝓘(ℝ,Ω) STModel F 0 (actualSignedArmNormalSlot i)=written (φ 0) (mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Z₀) φ 0 (actualSignedArmNormalSlot i)):=
    mfderiv_comp_apply 0 sm tφ (actualSignedArmNormalSlot i)
  have e₁:mfderiv 𝓘(ℝ,E₀) 𝓘(ℝ,Z₀) η p u=actualSignedArmWrittenLeg i:=by rw [mfderiv_eq_fderiv,fη.fderiv];exact lk
  have e₂:mfderiv 𝓘(ℝ,Ω) 𝓘(ℝ,Z₀) φ 0 (actualSignedArmNormalSlot i)=actualSignedArmWrittenLeg i:=by rw [mfderiv_eq_fderiv,fφ.fderiv];exact bk
  exact ⟨chain.trans (congrArg₂ written p0 e₁),chain'.trans (congrArg₂ written φ0 e₂)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_physical_fixed_angle_normal_slice_and_the_full_signed_material_source_give_the_identical_two_original_columns
