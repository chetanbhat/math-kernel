namespace MiniKernel;

/// <summary>
/// CLI (<c>mini-kernel &lt;file.mk&gt;</c>) plus a dependency-free
/// <c>selftest</c> runner, so the port verifies itself with no test
/// framework packages. <c>SelfTest</c> mirrors the Rust unit tests case for
/// case, then elaborates the shared <c>examples/*.mk</c> files (located by
/// walking up from the build output directory), so the two implementations
/// check each other on identical inputs. Exit codes match the Rust CLI:
/// 0 checked, 1 proof/elaboration failure, 2 usage or I/O error.
/// </summary>
public static class Program
{
    public static int Main(string[] args)
    {
        if (args.Length == 1 && args[0] == "selftest")
        {
            return SelfTest.Run();
        }
        if (args.Length != 1)
        {
            Console.Error.WriteLine("usage: mini-kernel <file.mk> | selftest");
            return 2;
        }
        string src;
        try
        {
            src = File.ReadAllText(args[0]);
        }
        catch (Exception e)
        {
            Console.Error.WriteLine($"cannot read {args[0]}: {e.Message}");
            return 2;
        }
        try
        {
            var (_, log) = Syntax.ElaborateSource(src);
            foreach (string line in log)
            {
                Console.WriteLine(line);
            }
            return 0;
        }
        catch (KernelException e)
        {
            Console.Error.WriteLine($"error: {e.Message}");
            return 1;
        }
    }
}
