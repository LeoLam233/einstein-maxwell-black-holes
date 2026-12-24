import C30RSeatEndsTheCanonicalAngularBoundaryTracesOfTheThreeOriginalADMPotentialsAreSmoothInTheSelectedRimClockChartsOfTheSameWhollyAttainedOrPartlyMissingEnd
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem actualScalarTraceAlongAnyPositiveRindlerRay
 {H:ClassificationInput (M:=M) (S:=S)}{t:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t)
 {G:Ω×C→M}{κ:ℝ}{i:C}(A:OriginalCountedPhysicalRindlerPatch H G κ i)
 (B:OriginalLiteralSignedRindlerPotentialRoom adm A)(u v:ℝ)(hu:0<u)(hv:0<v)(y:C)(hy:y∈B.near):
 let x:=c30rTod5LiftArmScreen (A.θ y)
 (∀ᶠ r in 𝓝[>] (0:ℝ),G ((u*r,v*r),y)∈H.outside) ∧
 Tendsto (fun r:ℝ=>let p:=G ((u*r,v*r),y);(adm.electric p,adm.magnetic p,adm.twist p))
   (𝓝[>] (0:ℝ)) (𝓝 (B.E₀ x,B.B₀ x,B.Ψ₀ x)):=by
 intro x
 let p:ℝ→E:=fun r=>x+r • (u • eAxis 0+v • eAxis 1)
 have pc:Continuous p:=continuous_const.add (continuous_id.smul continuous_const)
 have pz:p 0=x:=by simp [p]
 have live:p 0∈B.O:=by rw [pz];exact B.contains (B.live y hy)
 have l:∀ᶠ r in 𝓝[>] (0:ℝ),p r∈B.O:=mem_nhdsWithin_of_mem_nhds (pc.continuousAt (B.O.isOpen.mem_nhds live))
 have coords(r:ℝ):(p r 0=u*r) ∧ (p r 1=v*r) ∧ ((p r 2,p r 3)=A.θ y):=by
   refine ⟨?_,?_,Prod.ext ?_ ?_⟩ <;> simp [p,x,c30rTod5LiftArmScreen,eAxis,mul_comm]
 have paid:∀ᶠ r in 𝓝[>] (0:ℝ),G ((u*r,v*r),y)∈H.outside ∧
    (B.E₀ (p r),B.B₀ (p r),B.Ψ₀ (p r))=(let Q:=G ((u*r,v*r),y);(adm.electric Q,adm.magnetic Q,adm.twist Q)):=by
   filter_upwards [self_mem_nhdsWithin,l] with r hr hl
   have z:=coords r
   have z₀:0<p r 0:=by rw [z.1];exact mul_pos hu hr
   have z₁:0<p r 1:=by rw [z.2.1];exact mul_pos hv hr
   have phys:=A.positive_room _ (B.under hl) z₀ z₁
   obtain ⟨eq,e,b,w⟩:=B.real _ hl z₀ z₁
   rw [z.1,z.2.1,z.2.2,A.θ.left_inv (B.θsource hy)] at eq e b w
   exact ⟨eq ▸ phys.2.1,Prod.ext e (Prod.ext b w)⟩
 refine ⟨paid.mono (fun _ h=>h.1),?_⟩
 let f:=fun z:E=>(B.E₀ z,B.B₀ z,B.Ψ₀ z)
 have sc:ContDiffOn ℝ ∞ f B.O:=B.smooth.1.prodMk (B.smooth.2.1.prodMk B.smooth.2.2)
 have co:ContinuousAt (f∘p) 0:=(sc.continuousOn.continuousAt (B.O.isOpen.mem_nhds live)).comp pc.continuousAt
 have tg:Tendsto (f∘p) (𝓝[>] (0:ℝ)) (𝓝 (f x)):=by simpa only [Function.comp_apply,pz] using (co.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
 exact tg.congr' (paid.mono (fun _ h=>h.2))

/-- The canonical potential triple is stationary even on the missing
physical corner: compare the actual diagonal with its genuinely boosted
ray inside the exterior and take the original three one-sided limits. -/
theorem all_three_original_ADM_trace_functions_of_a_marked_mixed_rim_are_invariant_under_its_actual_angular_action_for_every_true_stationary_time
 {H:ClassificationInput (M:=M) (S:=S)}{t:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t)
 {G:Ω×C→M}{κ:ℝ}(A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i)
 (B:∀i,OriginalLiteralSignedRindlerPotentialRoom adm (A i))(tr:C→V₃)
 (known:∀i,∀y∈(B i).near,let q:=c30rTod5LiftArmScreen ((A i).θ y);tr y=((B i).E₀ q,(B i).B₀ q,(B i).Ψ₀ q))
 (η:ℝ)(hp:0<η)(P:ℝ×C→C)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
     G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),P (s,y))=H.flow.eval s (G (p,y))):
 ∀s:ℝ,∀y:C,tr (P (s,y))=tr y:=by
 intro s y
 let a:=Real.exp (κ*s)
 let b:=Real.exp (-(κ*s))
 let w:=P (s,y)
 have ap:0<a:=Real.exp_pos _
 have bp:0<b:=Real.exp_pos _
 let h:=fun p:M=>(adm.electric p,adm.magnetic p,adm.twist p)
 have k:=actualScalarTraceAlongAnyPositiveRindlerRay adm (A y) (B y) 1 1 one_pos one_pos y (B y).center
 have original:(∀ᶠ r in 𝓝[>] (0:ℝ),G ((r,r),y)∈H.outside) ∧
      Tendsto (fun r:ℝ=>h (G ((r,r),y))) (𝓝[>] (0:ℝ)) (𝓝 (tr y)):=by
   rw [known y y (B y).center];simpa only [one_mul,h] using k
 have actual:Tendsto (fun r:ℝ=>h (G ((a*r,b*r),w))) (𝓝[>] (0:ℝ)) (𝓝 (tr w)):=by
   rw [known w w (B w).center];exact (actualScalarTraceAlongAnyPositiveRindlerRay adm (A w) (B w) a b ap bp w (B w).center).2
 have ea:0<η/a:=div_pos hp ap
 have eb:0<η/b:=div_pos hp bp
 have same:(fun r:ℝ=>h (G ((r,r),y)))=ᶠ[𝓝[>] (0:ℝ)] fun r:ℝ=>h (G ((a*r,b*r),w)):=by
   filter_upwards [self_mem_nhdsWithin,original.1,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ea),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds eb)] with r rpos outside rη ra rb
   have rr:0<r:=rpos
   have H₁:(r,r)∈truePositiveNormalSquare η:=⟨⟨rr,rη⟩,rr,rη⟩
   have aη:a*r<η:=by rw [mul_comm];exact (lt_div_iff₀ ap).mp ra
   have bη:b*r<η:=by rw [mul_comm];exact (lt_div_iff₀ bp).mp rb
   have H₂:(a*r,b*r)∈truePositiveNormalSquare η:=⟨⟨mul_pos ap rr,aη⟩,mul_pos bp rr,bη⟩
   have move:G ((a*r,b*r),w)=H.flow.eval s (G ((r,r),y)):=act _ H₁ s H₂ y
   have e:=adm.potentialsStationary _ outside s
   have z:=adm.twistStationary _ outside s
   dsimp only [h];rw [move,e.1,e.2,z]
 exact tendsto_nhds_unique actual (original.2.congr' same)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_three_original_ADM_trace_functions_of_a_marked_mixed_rim_are_invariant_under_its_actual_angular_action_for_every_true_stationary_time
