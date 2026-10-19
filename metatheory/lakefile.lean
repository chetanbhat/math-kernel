import Lake
open Lake DSL

package «mini-kernel-metatheory» where

@[default_target]
lean_lib MiniKernel where
  roots := #[`MiniKernel, `MiniKernel.PortCorrespondence, `MiniKernel.FunctionSafety, `MiniKernel.DependentPi,
    `MiniKernel.Sigma, `MiniKernel.Sum, `MiniKernel.WhnfEvaluator,
    `MiniKernel.SyntaxSugar,
    `MiniKernel.DefeqEvaluator]
