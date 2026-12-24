import C30RTod5TheActuallySelectedExtremeGaussianWriterAtTheSameSmallFixedAlphaRoofHitsItsOriginalOldGraphEvent
import C30RTod5TheOriginalExtremeFixedAlphaChangeHasAnActualSmoothLocalInverseAndExactTimeAndRadiusAxesR3

namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "A" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,A)
local notation "I₃" => (RModel.prod I₂)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace A C][IsManifold I₂ ∞ C]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The actual normalized old extreme height is a smooth graph in
its fixed-alpha native receiving window, not just a numerical trace.
Its points on the whole open comparison window hit the identical
original maximal section through the true corotating four-writer. -/
theorem c30rTod5_the_real_fixed_alpha_height_and_the_same_original_extreme_material_writer_register_the_exact_smooth_old_maximal_roof
    (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))
    (J:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
    (b l s₀ B σ η Gmax:ℝ)(ss:σ^2=1)(ηp:0<η)(gm:0<Gmax)
    (γ:∀y,0<Γ y ∧ Γ y≤Gmax)
    (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
    (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
    (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,
      H.flow.eval t (J r v)=J r (v.1+σ*t,P.eval (σ*t) v.2))
    (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=
      J (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
    (u:Q→ℝ)(h:ℝ×C→ℝ)(tar:e.target=Ioi b×ˢ(univ:Set C))
    (height:∀q∈e.source,s₀≤(e q).1→|u q|≤B+17*(Real.exp (-(e q).1))^(-(1/2:ℝ)))
    (read:∀d>l,∀α:C,h (d,α)=σ*u (e.symm (d,P.eval (-h (d,α)) (Φ (α,-(Real.exp (-d)*h (d,α)))))))
    (hs:ContMDiffOn I₃ RModel ∞ h (Ioi l×ˢ(univ:Set C)))
    (i:C)(as:ContMDiffOn I₂ I₂ ∞ (chartAt A i).symm (chartAt A i).target):
    ∀d>0,∃ε₀>0,∀ε∈Ioo (0:ℝ) ε₀,
      let a:=chartAt A i
      let ζ:V→A:=fun x=>(x 1,x 2)
      let depth:V→ℝ:=fun x=> -Real.log (ε*x 0)
      let U:={x:V|x 0∈Ioo (1/4:ℝ) 4 ∧ ζ x∈a.target}
      let v:V→ℝ:=fun x=>ε*h (depth x,a.symm (ζ x))
      let j:=actualGraphTiltedRepackImmersion v
      let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
      let X:=originalChargedScaledCorotatingEvent J i Γ Φ ε
      let β:=fun x:V=>Φ (a.symm (ζ x),-(x 0*v x))
      let q:=fun x:V=>e.symm (depth x,P.eval (-(v x/ε)) (β x))
      IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧
      ∀x∈U,|v x|≤d/2 ∧ q x∈e.source ∧
        (β x∈a.source→X (Ψ (j x))=(N.product (u (q x),q x)).val):=by
  intro d dp
  obtain ⟨η₀,η₀p,roof⟩:=
    c30rTod5_the_same_actual_extreme_fixed_alpha_height_and_original_clock_write_the_very_same_physical_maximal_section_at_all_small_scales
      N e J Γ Φ P b l s₀ B σ η Gmax ss ηp gm γ invP invΦ comm flight event u h tar height read d dp
  refine ⟨η₀,η₀p,?_⟩
  intro ε ep a ζ depth U v j Ψ X β q
  let r₀:V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) 0
  let r₁:V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) 1
  let r₂:V→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) 2
  have zc:ContDiff ℝ ∞ ζ:=by
    change ContDiff ℝ ∞ (fun x:V=>(r₁ x,r₂ x))
    exact r₁.contDiff.prodMk r₂.contDiff
  have rc:ContDiff ℝ ∞ (fun x:V=>x 0):=r₀.contDiff
  have Uo:IsOpen U:=(isOpen_Ioo.preimage rc.continuous).inter (a.open_target.preimage zc.continuous)
  have rp(x:V)(hx:x∈U):0<ε*x 0:=mul_pos ep.1 ((by norm_num:0<(1/4:ℝ)).trans hx.1.1)
  have dc:ContDiffOn ℝ ∞ depth U:=
    ((contDiffOn_const.mul rc.contDiffOn).log (fun x hx=>(rp x hx).ne')).neg
  have dm:ContMDiffOn CutModel RModel ∞ depth U:=contMDiffOn_iff_contDiffOn.mpr dc
  have zm:ContMDiffOn CutModel I₂ ∞ ζ U:=contMDiffOn_iff_contDiffOn.mpr zc.contDiffOn
  have am:ContMDiffOn CutModel I₂ ∞ (a.symm∘ζ) U:=
    as.comp zm (fun _ hx=>hx.2)
  have maps:MapsTo (fun x=>(depth x,a.symm (ζ x))) U (Ioi l×ˢ(univ:Set C)):=by
    intro x hx
    have q:=roof ε ep (x 0) (Ioo_subset_Icc_self hx.1) (a.symm (ζ x))
    exact ⟨q.1,mem_univ _⟩
  have hm:ContMDiffOn CutModel RModel ∞ (fun x=>h (depth x,a.symm (ζ x))) U:=
    hs.comp (dm.prodMk am) maps
  refine ⟨Uo,contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp hm),?_⟩
  intro x hx
  obtain ⟨_,qS,_,hv,hit⟩:=roof ε ep (x 0) (Ioo_subset_Icc_self hx.1) (a.symm (ζ x))
  refine ⟨hv,qS,fun b=>?_⟩
  have eq:Ψ (j x)=c30rTod5CanonicalTravelSlots.symm (v x,x 0,a (β x)):=by
    change c30rTod5CanonicalTravelSlots.symm
      (v x,x 0,a (Φ (a.symm (ζ x),(-1)*(x 0*v x))))=_
    rw [neg_one_mul]
  rw [eq]
  exact hit i b

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_fixed_alpha_height_and_the_same_original_extreme_material_writer_register_the_exact_smooth_old_maximal_roof
