import TOD4_ORIGINAL_KOMAR_UNSIGNED_R2
import TOD4_ACTUAL_EXTERIOR_ONE_R6

namespace EMClassification.Tod4
open Set Filter
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1300000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actualOriginalKomar_signed_chart
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (p : M) (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (hd : (extChartAt STModel p).symm x ∈ H.outside) (i j k : Ix4) :
    let G := coordTensor H.g p
    let V := writtenGenerator H.flow p
    let K := actualExteriorOne (fun y => H.g y (H.T y))
    exteriorDerivative (coordTensor (actualOrientedDual o H.g K) p) x i j k =
      o.sign p x * (2 * komarStarRicci G V x i j k) := by
  let G := coordTensor H.g p
  let V := writtenGenerator H.flow p
  let K := actualExteriorOne (fun y => H.g y (H.T y))
  let e := extChartAt STModel p
  let U := e.target ∩ e.symm ⁻¹' H.outside
  have hU : IsOpen U := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) H.actualOutside_isOpen
  have he (b c : Ix4) :
      (fun z => coordTensor (actualOrientedDual o H.g K) p z b c) =ᶠ[𝓝 x]
        fun z => o.sign p x * hodgeTwo G (writtenKillingTwo G V) z b c := by
    filter_upwards [hU.mem_nhds (show x ∈ U from ⟨hx,hd⟩),
        orientationSign_germ H.actualOutside_isOpen o p x hx hd] with z hz hs
    change o.sign p z = o.sign p x at hs
    have hK : coordTensor K p z = writtenKillingTwo G V z := by
      ext a b
      exact actualKillingTwo_is_exteriorOne H p z hz.1 a b
    rw [actualOrientedDual_chart_receipt o H.g K H.lorentz p z hz.1 hz.2 b c,hs]
    unfold hodgeTwo raiseTwo
    exact congrArg (fun W : Matrix Ix4 Ix4 ℝ =>
      o.sign p x * ((Real.sqrt (-(G z).det)/2) *
        ∑ a : Ix4, ∑ b' : Ix4, leviCivita b c a b' *
          (∑ i : Ix4, ∑ j : Ix4, ((G z)⁻¹) a i * ((G z)⁻¹) b' j * W i j))) hK
  have hComp (a b c : Ix4) :
      chartPartial (fun z => coordTensor (actualOrientedDual o H.g K) p z b c) x a =
        chartPartial (fun z => o.sign p x * hodgeTwo G (writtenKillingTwo G V) z b c) x a :=
    congrArg (fun L : SpaceTimeModel →L[ℝ] ℝ => L (eAxis a)) (he b c).fderiv_eq
  change exteriorDerivative (coordTensor (actualOrientedDual o H.g K) p) x i j k =
    o.sign p x * (2 * komarStarRicci G V x i j k)
  unfold exteriorDerivative
  rw [hComp i j k,hComp j k i,hComp k i j]
  have hKom := actualOriginalKomar_unsigned_chart H p x hx i j k
  change exteriorDerivative (hodgeTwo G (writtenKillingTwo G V)) x i j k =
    2 * komarStarRicci G V x i j k at hKom
  unfold exteriorDerivative at hKom
  rcases o.sign_unit p x hx hd with hs | hs
  · simpa only [hs,one_mul] using hKom
  · simp only [hs,neg_mul,one_mul,chartPartial,fderiv_fun_neg,neg_apply] at hKom ⊢
    linarith only [hKom]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalKomar_signed_chart