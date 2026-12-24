import C30RTod5TheOriginalHeterogeneousMaterialAngularFieldsGiveTheSameIntrinsicPhysicalCapModelInEveryExactTerminalRoomR2
import C30RSeatEndsTheActualThreeCanonicalPotentialTracesAndTheSamePhysicalAngularScreenProduceTheSmoothPositiveParameterizedInnerCapAndReturnTheUnchangedCapAtOneR3
namespace EMClassification.Tod4
open Set Filter Function C30RSeatEnds
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {Y V : I→Type*} [∀ i,TopologicalSpace (Y i)] [∀i,NormedAddCommGroup (V i)] [∀i,NormedSpace ℝ (V i)]
  [∀ i,ChartedSpace (V i) (Y i)] {J : I→Type*}

variable {M U : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U] [ChartedSpace SpaceModel U] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ U]
  {H : ClassificationInput (M:=M) (S:=U)}
variable {K : Set (C30RBase H)} {d : K→ℝ}
  {A : ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) (Σ i,J i) E}
  {L : (ℝ×E)≃L[ℝ]SpaceModel} {R : C30RTod5ActualSameTruncationShellRoster A L I}
  {S₀ : Set ℝ}


theorem c30r_the_same_actual_installed_terminal_cap_at_parameter_one_reads_its_own_four_physical_fields_and_needs_no_external_canonical_cap_change_even_outside_a_chart_target
 (O:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ))
 (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=V) Y)
 (θ:∀i,J i→OpenPartialHomeomorph (Y i) E)
 (install:∀j z,O.Γ j z=G.capGamma θ j z ∧ O.γ j z=G.capScreen θ j z ∧
   O.Y j z=G.capY θ j z ∧ O.W j z=G.capW θ j z)
 (i:I)(Γ:Y i→ℝ)(γ:(y:Y i)→TangentSpace (𝓘(ℝ,V i)) y→L[ℝ]TangentSpace (𝓘(ℝ,V i)) y→L[ℝ]ℝ)
 (U W:(y:Y i)→TangentSpace (𝓘(ℝ,V i)) y)
 (same:∀y,G.Γ i 1 y=Γ y ∧ G.γ i 1 y=γ y ∧ G.Yfield i 1 y=U y ∧ G.Wfield i 1 y=W y)
 (trace:Y i→ℝ×ℝ×ℝ):
 ∀k:J i,let j:Σ i,J i:=⟨i,k⟩;let a:=θ i k
 (∀y∈a.source,O.Γ j (1,a y)=Γ y ∧
   (∀v w:E,O.γ j (1,a y) v w=γ y
       (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V i)) a.symm (a y) v)
       (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V i)) a.symm (a y) w)) ∧
   O.Y j (1,a y)=mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) a y (U y) ∧
   O.W j (1,a y)=mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) a y (W y)) ∧
 (∀n:E,let g:=O.γ j (1,n);let Y₀:=O.Y j (1,n);let u:=trace (a.symm n)
   let h:=actualAngularCapCanonicalFactor 1 (g Y₀ Y₀) u.1 u.2.1 u.2.2
   O.Γ j (1,n)=h*O.Γ j (1,n) ∧ O.γ j (1,n)=h • c30rTod5NativeSharpEndScreen g Y₀ (actualAngularCapJitter 1) ∧
   O.Y j (1,n)=Y₀ ∧ O.W j (1,n)=O.W j (1,n)):=by
 intro k j a
 constructor
 · intro y hy
   have left:a.symm (a y)=y:=a.left_inv hy
   obtain ⟨ig,iscr,iu,iw⟩:=install j (1,a y)
   obtain ⟨Γ₀,γ₀,Y₀,W₀⟩:=same y
   change O.Γ j (1,a y)=G.Γ i 1 (a.symm (a y)) at ig
   let xmap:E→L[ℝ]V i:=mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,V i)) a.symm (a y)
   let g0:(Y i)→V i→L[ℝ]V i→L[ℝ]ℝ:=fun x=>G.γ i 1 x
   change O.γ j (1,a y)=(g0 (a.symm (a y))).bilinearComp xmap xmap at iscr
   change O.Y j (1,a y)=mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) a (a.symm (a y)) (G.Yfield i 1 (a.symm (a y))) at iu
   change O.W j (1,a y)=mfderiv (𝓘(ℝ,V i)) (𝓘(ℝ,E)) a (a.symm (a y)) (G.Wfield i 1 (a.symm (a y))) at iw
   rw [left,Γ₀] at ig
   have eqg:g0 y=(γ y:V i→L[ℝ]V i→L[ℝ]ℝ):=γ₀
   rw [left,eqg] at iscr
   rw [left,Y₀] at iu
   rw [left,W₀] at iw
   exact ⟨ig,fun v w=>congrArg (fun h:E→L[ℝ]E→L[ℝ]ℝ=>h v w) iscr,iu,iw⟩
 · intro n g Y₀ u h
   have dz:actualAngularCapCanonicalD 1 (g Y₀ Y₀) u.1 u.2.1 u.2.2=1:=by unfold actualAngularCapCanonicalD;ring
   have z:actualAngularCapJitter 1=0:=by norm_num [actualAngularCapJitter]
   have f:h=1:=by simp [h,actualAngularCapCanonicalFactor,dz,z]
   refine ⟨by rw [f,one_mul],?_,rfl,rfl⟩
   ext v w
   simp [f,z,g,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,
     ContinuousLinearMap.smul_apply,smul_eq_mul]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_the_same_actual_installed_terminal_cap_at_parameter_one_reads_its_own_four_physical_fields_and_needs_no_external_canonical_cap_change_even_outside_a_chart_target
