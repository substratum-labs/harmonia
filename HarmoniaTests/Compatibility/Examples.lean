import Harmonia.Examples.Foundation
import Harmonia.Examples.Distributed

open Harmonia

example : ∃ s, Foundation.Examples.counter.init s := Foundation.Examples.counter_initial
example : Distributed.Config Nat := Distributed.Examples.pair
