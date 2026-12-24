import C30RTod5TheActualCanonicalAngularCapFieldsInTheSameHeterogeneousBookR6
import C30RTod6TheSameTrueAngularErnstEndDataAndOriginalRotationGiveTheWeightedCancellationOfEveryActuallyDeformedNondegeneratePowerCap
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace C30RSeatEnds
open Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe uI uY uV uK
variable {I:Type uI}[Fintype I]{Y:I→Type uY}{V:I→Type uV}
  [∀i,TopologicalSpace (Y i)][∀i,NormedAddCommGroup (V i)][∀i,NormedSpace ℝ (V i)]
  [∀i,ChartedSpace (V i) (Y i)]{K:I→Type uK}
local notation "Ω"=>(ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Book" => C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=V) Y

private theorem actualCanonicalEndRankPullToTheChosenChart6
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup F][NormedSpace ℝ F]
    (g:E→L[ℝ]E→L[ℝ]ℝ)(B:F→L[ℝ]E)(J:E→L[ℝ]F)(v:E)(inv:B (J v)=v)
    (l h:ℝ):
    (h • c30rTod5NativeSharpEndScreen g v l).bilinearComp B B =
      h • c30rTod5NativeSharpEndScreen (g.bilinearComp B B) (J v) l:=by
  ext a b
  simp [c30rTod5NativeSharpEndScreen,ContinuousLinearMap.bilinearComp,inv]

theorem c30rTod6_the_true_angular_book_and_its_original_three_Ernst_traces_read_the_same_rank_one_perturbation_in_the_actual_terminal_chart
    (G:Book)(inner:I→Bool)(trace:∀i,Y i→ℝ×ℝ×ℝ)
    (θ:∀i,K i→OpenPartialHomeomorph (Y i) Ω)(j:Σ i,K i)(flag:inner j.1=true)
    (θS:∀i k,ContMDiffOn (𝓘(ℝ,V i)) PC ∞ (θ i k) (θ i k).source)
    (θI:∀i k,ContMDiffOn PC (𝓘(ℝ,V i)) ∞ (θ i k).symm (θ i k).target)
    (z:ℝ×Ω)(zt:z.2∈(θ j.1 j.2).target):
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G inner trace
    let snap:ℝ×Ω→ℝ×Ω:=fun v=>(1,v.2)
    let Γ:=G.capGamma θ j∘snap
    let g:=G.capScreen θ j∘snap
    let Y₀:=G.capY θ j∘snap
    let tr:ℝ×Ω→ℝ×ℝ×ℝ:=fun z=>trace j.1 ((θ j.1 j.2).symm z.2)
    let h:=fun w:ℝ×Ω=>actualAngularCapCanonicalFactor w.1 (g w (Y₀ w) (Y₀ w)) (tr w).1 (tr w).2.1 (tr w).2.2
    (G'.capGamma θ j z=h z*Γ z) ∧
    (G'.capScreen θ j z=h z • c30rTod5NativeSharpEndScreen (g z) (Y₀ z) (actualAngularCapJitter z.1)) ∧
    G'.capY θ j z=G.capY θ j (snap z) ∧ G'.capW θ j z=G.capW θ j (snap z):=by
  intro G' snap Γ g Y₀ tr h
  let e:=θ j.1 j.2
  let y:=e.symm z.2
  let A:Ω→L[ℝ]V j.1:=mfderiv PC (𝓘(ℝ,V j.1)) e.symm z.2
  let J:V j.1→L[ℝ]Ω:=mfderiv (𝓘(ℝ,V j.1)) PC e y
  have xT:z.2∈e.target:=zt
  have yS:y∈e.source:=e.map_target xT
  have xx:e y=z.2:=e.right_inv xT
  have dI:ContMDiffAt PC (𝓘(ℝ,V j.1)) ∞ e.symm z.2:=(θI j.1 j.2).contMDiffAt (e.open_target.mem_nhds xT)
  have dJ:ContMDiffAt (𝓘(ℝ,V j.1)) PC ∞ e y:=(θS j.1 j.2).contMDiffAt (e.open_source.mem_nhds yS)
  have near:(e.symm∘e : Y j.1→Y j.1)=ᶠ[𝓝 y](id:Y j.1→Y j.1):=
    (e.open_source.eventually_mem yS).mono (fun _ ht=>e.left_inv ht)
  let v:V j.1:=G.Yfield j.1 1 y
  have iv:A (J v)=v:=by
    have hp:=near.mfderiv_eq (I:=𝓘(ℝ,V j.1)) (I':=𝓘(ℝ,V j.1))
    rw [mfderiv_id] at hp
    have dIe:ContMDiffAt PC (𝓘(ℝ,V j.1)) ∞ e.symm (e y):=xx.symm ▸ dI
    have d:=mfderiv_comp_apply y (dIe.mdifferentiableAt (by simp)) (dJ.mdifferentiableAt (by simp))
      (v:TangentSpace (𝓘(ℝ,V j.1)) y)
    have h:=d.symm.trans (DFunLike.congr_fun hp v)
    have hx : (mfderiv PC (𝓘(ℝ,V j.1)) e.symm (e y) : Ω→L[ℝ]V j.1) = A := by
      change (mfderiv PC (𝓘(ℝ,V j.1)) e.symm (e y) : Ω→L[ℝ]V j.1) = mfderiv PC (𝓘(ℝ,V j.1)) e.symm z.2
      rw [xx]
    have h' : (mfderiv PC (𝓘(ℝ,V j.1)) e.symm (e y) : Ω→L[ℝ]V j.1) (J v) = v := by
      change (mfderiv PC (𝓘(ℝ,V j.1)) e.symm (e y) : Ω→L[ℝ]V j.1) (J v) = v at h
      exact h
    rw [←hx]
    exact h'
  have rate:g z (Y₀ z) (Y₀ z)=G.γ j.1 1 y v v:=by
    change G.γ j.1 1 y (A (J v)) (A (J v))=_
    rw [iv]
  have hz:h z=actualAngularCapCanonicalFactor z.1 (G.γ j.1 1 y v v) (tr z).1 (tr z).2.1 (tr z).2.2:=by
    dsimp only [h];rw [rate]
  refine ⟨?_,?_,rfl,rfl⟩
  · rw [hz]
    simp [G',Γ,snap,y,e,v,tr,c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook,flag,
      C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels.capGamma]
  · rw [hz]
    let q₀ : V j.1→L[ℝ]V j.1→L[ℝ]ℝ := G.γ j.1 1 y
    let f₀ := actualAngularCapCanonicalFactor z.1 (q₀ v v) (tr z).1 (tr z).2.1 (tr z).2.2
    let qNew : V j.1→L[ℝ]V j.1→L[ℝ]ℝ := G'.γ j.1 z.1 y
    have h₀ : qNew =
        f₀ • c30rTod5NativeSharpEndScreen (E:=V j.1) q₀ v (actualAngularCapJitter z.1) := by
      change (if inner j.1 then _ else _) = _
      rw [if_pos (by rw [flag])]
      rfl
    change qNew.bilinearComp A A =
      f₀ • c30rTod5NativeSharpEndScreen (E:=Ω) (q₀.bilinearComp A A) (J v) (actualAngularCapJitter z.1)
    rw [h₀]
    exact actualCanonicalEndRankPullToTheChosenChart6 (E:=V j.1) (F:=Ω) q₀ A J v iv (actualAngularCapJitter z.1) f₀


/-- The parameter-dependent quantities are those read from the original heterogeneous
physical book. Flow, invariance and velocities in this statement concern only the
old real angular chart. No divergence or symmetry is asked of the deformed family. -/
theorem c30rTod6_the_measured_original_angular_isometry_and_its_three_physical_potential_traces_give_the_cancellations_of_that_same_actual_deformed_cap_book
    (G:Book)(inner:I→Bool)(trace:∀i,Y i→ℝ×ℝ×ℝ)
    (θ:∀i,K i→OpenPartialHomeomorph (Y i) Ω)(j:Σ i,K i)(flag:inner j.1=true)
    (θS:∀i k,ContMDiffOn (𝓘(ℝ,V i)) PC ∞ (θ i k) (θ i k).source)
    (θI:∀i k,ContMDiffOn PC (𝓘(ℝ,V i)) ∞ (θ i k).symm (θ i k).target)
    (O:Set Ω)(op:IsOpen O)(inside:O⊆(θ j.1 j.2).target)(z:Ω)(oz:z∈O)
    (τ:ℝ)(tp:0<τ)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(φ:ℝ×Ω→Ω)
    (φC:ContDiffOn ℝ ∞ φ (Ioo (-τ) τ ×ˢ O)):
    let oldΓ:=fun y:Ω=>G.capGamma θ j (1,y)
    let oldg:=fun y:Ω=>G.capScreen θ j (1,y)
    let tr:=fun y:Ω=>trace j.1 ((θ j.1 j.2).symm y)
    let oldY:=fun y:Ω=>G.capY θ j (1,y)
    let G':=c30rTod5OriginalCapErnstFieldsOnTheSameAngularBook G inner trace
    let Γ:=fun y:Ω=>G'.capGamma θ j (s,y)
    let γ:=c30rTod5WrittenSymmetricPlaneGram (fun y:Ω=>G'.capScreen θ j (s,y))
    let Y':=fun y:Ω=>G'.capY θ j (s,y)
    ContDiffOn ℝ ∞ oldΓ O → ContDiffOn ℝ ∞ oldg O → ContDiffOn ℝ ∞ tr O →
    (∀y∈O,0<oldΓ y ∧ (∀v w,oldg y v w=oldg y w v) ∧ ∀v,v≠0→0<oldg y v v)→
    (∀y∈O,φ (0,y)=y)→
    (∀ᶠ t:ℝ in 𝓝 0,(fun r:ℝ=>φ (t,φ (r,z)))=ᶠ[𝓝 0](fun r=>φ (r,φ (t,z))))→
    (∀ᶠ t:ℝ in 𝓝 0,(∀v w:Ω,oldg (φ (t,z)) (fderiv ℝ φ (t,z) (0,v)) (fderiv ℝ φ (t,z) (0,w))=oldg z v w) ∧
                 oldΓ (φ (t,z))=oldΓ z ∧ tr (φ (t,z))=tr z)→
    (∀y∈O,oldY y=c30rTod5NativeWrittenAngularVelocity φ y)→
    0<Γ z ∧ 0<(γ z).det ∧ DifferentiableAt ℝ Γ z ∧
    DifferentiableAt ℝ (fun y=>Real.sqrt (γ y).det) z ∧ DifferentiableAt ℝ Y' z ∧
    fderiv ℝ Γ z (Y' z)=0 ∧ c30rTod5ActualPlaneVectorDivergence (fun y=>Real.sqrt (γ y).det • Y' y) z=0:=by
  intro oldΓ oldg tr oldY G' Γ γ Y' hΓ hg htr pos id₀ group isom drv
  let Yv:=c30rTod5NativeWrittenAngularVelocity φ
  let scale(y:Ω):=actualAngularCapCanonicalFactor s (oldg y (Yv y) (Yv y)) (tr y).1 (tr y).2.1 (tr y).2.2
  let core:=fun y:Ω=>scale y*oldΓ y
  let rank:=fun y:Ω=>scale y • c30rTod5NativeSharpEndScreen (oldg y) (Yv y) (actualAngularCapJitter s)
  let μ:=fun y:Ω=>Real.sqrt (c30rTod5WrittenSymmetricPlaneGram rank y).det
  have strict:=c30rTod6_the_same_original_finite_angular_isometry_and_its_actual_three_stationary_Ernst_traces_pay_the_true_normal_factor_and_area_current_cancellations_for_every_deformed_Rindler_power_barrier
    O op z oz τ tp s hs φ φC oldΓ (fun y=>(tr y).1) (fun y=>(tr y).2.1) (fun y=>(tr y).2.2)
    oldg hg hΓ htr.fst htr.snd.fst htr.snd.snd pos id₀ group
    (isom.mono (fun t h=>⟨h.1,h.2.1,congrArg Prod.fst h.2.2,congrArg (fun a:ℝ×ℝ×ℝ=>a.2.1) h.2.2,congrArg (fun a:ℝ×ℝ×ℝ=>a.2.2) h.2.2⟩))
  obtain ⟨positive,orient,dg,da,dy,constant,div⟩:=strict
  have fields(y:Ω)(h:y∈O):Γ y=core y ∧ G'.capScreen θ j (s,y)=rank y ∧ Y' y=Yv y:=by
    have act:=c30rTod6_the_true_angular_book_and_its_original_three_Ernst_traces_read_the_same_rank_one_perturbation_in_the_actual_terminal_chart
      G inner trace θ j flag θS θI (s,y) (inside h)
    have a:oldY y=Yv y:=drv y h
    let θs:=actualAngularCapCanonicalFactor s (oldg y (oldY y) (oldY y)) (tr y).1 (tr y).2.1 (tr y).2.2
    change (Γ y=θs*oldΓ y) ∧ (G'.capScreen θ j (s,y)=θs • c30rTod5NativeSharpEndScreen (oldg y) (oldY y) (actualAngularCapJitter s)) ∧ Y' y=oldY y ∧ _ at act
    have hθ:θs=scale y:=by dsimp only [θs,scale];rw [a]
    refine ⟨act.1.trans ?_,act.2.1.trans ?_,act.2.2.1.trans a⟩
    · rw [hθ]
    · rw [hθ,a]
  have near:=op.eventually_mem oz
  have Γeq:Γ=ᶠ[𝓝 z]core:=near.mono (fun y h=>(fields y h).1)
  have Ye:Y'=ᶠ[𝓝 z]Yv:=near.mono (fun y h=>(fields y h).2.2)
  have grams:γ=ᶠ[𝓝 z]c30rTod5WrittenSymmetricPlaneGram rank:=by
    filter_upwards [near] with y h
    dsimp only [γ,c30rTod5WrittenSymmetricPlaneGram]
    rw [(fields y h).2.1]
  have deq:(fun y=>Real.sqrt (γ y).det)=ᶠ[𝓝 z]μ:=grams.mono (fun _ h=>congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>Real.sqrt A.det) h)
  refine ⟨Γeq.self_of_nhds.symm ▸ positive,grams.self_of_nhds.symm ▸ orient,
            dg.congr_of_eventuallyEq Γeq,da.congr_of_eventuallyEq deq,dy.congr_of_eventuallyEq Ye,?_,?_⟩
  · rw [Γeq.fderiv_eq,Ye.self_of_nhds];exact constant
  · have cur:(fun y=>Real.sqrt (γ y).det • Y' y)=ᶠ[𝓝 z](fun y=>μ y • Yv y):=by
      filter_upwards [deq,Ye] with y h k
      change Real.sqrt (γ y).det • Y' y=μ y • Yv y
      rw [h,k]
    unfold c30rTod5ActualPlaneVectorDivergence at div ⊢
    rw [cur.fderiv_eq];exact div

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_true_angular_book_and_its_original_three_Ernst_traces_read_the_same_rank_one_perturbation_in_the_actual_terminal_chart
#print axioms EMClassification.Tod4.c30rTod6_the_measured_original_angular_isometry_and_its_three_physical_potential_traces_give_the_cancellations_of_that_same_actual_deformed_cap_book
