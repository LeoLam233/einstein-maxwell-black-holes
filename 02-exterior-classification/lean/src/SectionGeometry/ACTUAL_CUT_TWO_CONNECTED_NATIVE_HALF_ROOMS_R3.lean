import TOD4_S1_ACTUAL_CUT_SIDE_CONNECTED_FROM_TRUE_HALF_ROOMS
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A single genuine open room and its native product coordinates
attach both connected half-rooms and both signed closures. -/
theorem actualS1_native_clock_produces_both_connected_half_rooms
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P F O : Set X) (D : Set (ℝ×E)) (x : X) (z : E)
    (o : IsOpen O) (d : IsOpen D) (xO : x∈O) (zD : ((0:ℝ),z)∈D)
    (read : ℝ×E→X) (label : X→ℝ×E)
    (rC : ContinuousOn read D) (lC : ContinuousOn label O)
    (rm : MapsTo read D O)
    (il : ∀ y∈O,read (label y)=y) (ir : ∀ y∈D,label (read y)=y)
    (Xz : label x=(0,z))
    (signs : ∀ y∈O,(y∈P↔(label y).1<0)∧(y∈F↔0<(label y).1)) :
    x∈closure P ∧ x∈closure F ∧
      ∃ W : Set X,IsOpen W ∧ x∈W ∧ IsPreconnected (W∩P) ∧ IsPreconnected (W∩F) := by
  obtain ⟨δ,δ0,δD⟩ := Metric.mem_nhds_iff.mp (d.mem_nhds zD)
  let Q := Ioo (-δ) δ ×ˢ ball z δ
  have qD : Q⊆D := by
    rintro ⟨t,y⟩ ⟨T,Y⟩
    apply δD
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    have H : |t|<δ := abs_lt.mpr T
    exact ⟨by simpa only [Real.dist_eq,sub_zero] using H,Y⟩
  have Qo : IsOpen Q := isOpen_Ioo.prod isOpen_ball
  have zQ : ((0:ℝ),z)∈Q := ⟨⟨neg_lt_zero.mpr δ0,δ0⟩,mem_ball_self δ0⟩
  let W := O∩label ⁻¹' Q
  have Wo : IsOpen W := lC.isOpen_inter_preimage o Qo
  have xW : x∈W := ⟨xO,by change label x∈Q; rwa [Xz]⟩
  let QL := Ioo (-δ) 0 ×ˢ ball z δ
  let QR := Ioo 0 δ ×ˢ ball z δ
  have ql : QL⊆Q := fun y Y=>⟨⟨Y.1.1,Y.1.2.trans δ0⟩,Y.2⟩
  have qr : QR⊆Q := fun y Y=>⟨⟨(neg_lt_zero.mpr δ0).trans Y.1.1,Y.1.2⟩,Y.2⟩
  have EI (y : ℝ×E) (Y : y∈Q) : read y∈W := by
    refine ⟨rm (qD Y),?_⟩
    change label (read y)∈Q
    rwa [ir y (qD Y)]
  have eqP : W∩P=read '' QL := by
    ext t
    constructor
    · rintro ⟨⟨O',Q'⟩,P'⟩
      exact ⟨label t,⟨⟨Q'.1.1,((signs t O').1).mp P'⟩,Q'.2⟩,il t O'⟩
    · rintro ⟨y,Y,rfl⟩
      have w := EI y (ql Y)
      exact ⟨w,((signs _ w.1).1).mpr (by rw [ir y (qD (ql Y))]; exact Y.1.2)⟩
  have eqF : W∩F=read '' QR := by
    ext t
    constructor
    · rintro ⟨⟨O',Q'⟩,F'⟩
      exact ⟨label t,⟨⟨((signs t O').2).mp F',Q'.1.2⟩,Q'.2⟩,il t O'⟩
    · rintro ⟨y,Y,rfl⟩
      have w := EI y (qr Y)
      exact ⟨w,((signs _ w.1).2).mpr (by rw [ir y (qD (qr Y))]; exact Y.1.1)⟩
  have read0 : read (0,z)=x := Xz ▸ il x xO
  let h : ℝ→ℝ×E := fun t=>(t,z)
  have hC : Continuous h := continuous_id.prodMk continuous_const
  have Rc : ContinuousAt read (h 0) := rC.continuousAt (d.mem_nhds zD)
  have c : ContinuousAt (fun t : ℝ=>read (t,z)) 0 := Rc.comp hC.continuousAt
  have L : Tendsto (fun t : ℝ=>read (t,z)) (𝓝[<] (0:ℝ)) (𝓝 x) :=
    read0 ▸ (c.tendsto.mono_left nhdsWithin_le_nhds)
  have R : Tendsto (fun t : ℝ=>read (t,z)) (𝓝[>] (0:ℝ)) (𝓝 x) :=
    read0 ▸ (c.tendsto.mono_left nhdsWithin_le_nhds)
  have leftHalf : ∀ᶠ t in 𝓝[<] (0:ℝ),read (t,z)∈P := by
    have A : ∀ᶠ t in 𝓝 (0:ℝ),-δ<t := Ioi_mem_nhds (neg_lt_zero.mpr δ0)
    have B : ∀ᶠ t in 𝓝[<] (0:ℝ),t<0 := self_mem_nhdsWithin
    filter_upwards [A.filter_mono nhdsWithin_le_nhds,B] with t T U
    have V : (t,z)∈QL := ⟨⟨T,U⟩,mem_ball_self δ0⟩
    exact (show read (t,z)∈W∩P from eqP.symm ▸ mem_image_of_mem read V).2
  have rightHalf : ∀ᶠ t in 𝓝[>] (0:ℝ),read (t,z)∈F := by
    have A : ∀ᶠ t in 𝓝 (0:ℝ),t<δ := Iio_mem_nhds δ0
    have B : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t := self_mem_nhdsWithin
    filter_upwards [A.filter_mono nhdsWithin_le_nhds,B] with t T U
    have V : (t,z)∈QR := ⟨⟨U,T⟩,mem_ball_self δ0⟩
    exact (show read (t,z)∈W∩F from eqF.symm ▸ mem_image_of_mem read V).2
  refine ⟨isClosed_closure.mem_of_tendsto L (leftHalf.mono fun _ H=>subset_closure H),
    isClosed_closure.mem_of_tendsto R (rightHalf.mono fun _ H=>subset_closure H),W,Wo,xW,?_⟩
  rw [eqP,eqF]
  exact ⟨(((convex_Ioo (-δ) 0).prod (convex_ball z δ)).isPreconnected).image read (rC.mono (ql.trans qD)),
    (((convex_Ioo (0:ℝ) δ).prod (convex_ball z δ)).isPreconnected).image read (rC.mono (qr.trans qD))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_native_clock_produces_both_connected_half_rooms